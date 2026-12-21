import Word3.StreamLaunch

/-!
Convert between frequency-major compact slabs and banks of tail vectors.
The transpose never touches a padded rank component. Empty dimensions have
zero visits, so no division by zero is executed.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l p q r c k slot : ℕ}

def txStep (slot : ℕ) : Code :=
  line [.bin 5 .sub 5 4, .bin 6 .div 5 (slot+3), .bin 7 .mod 5 (slot+3),
    .bin 7 .mul 7 (slot+2), .bin 7 .add 7 6, .bin 8 .add slot 5, .load 9 8,
    .bin 8 .add (slot+1) 7, .store 8 9]

def transpose (slot : ℕ) : Code :=
  .seq (line [.const 4 1, .bin 5 .mul (slot+2) (slot+3)]) (.loop 5 (txStep slot))

structure TxInput (slot p q r c : ℕ) (m : Store) : Prop where
  src : m slot = (p : ℤ)
  dst : m (slot+1) = (q : ℤ)
  rows : m (slot+2) = (r : ℤ)
  cols : m (slot+3) = (c : ℤ)

structure TxSpace (slot p q r c s w : ℕ) : Prop where
  low : 29 ≤ slot
  src : slot+4 ≤ p
  dst : slot+4 ≤ q
  left : p+r*c ≤ s
  right : q+c*r ≤ s
  disjoint : Separate p q (r*c)
  limit : s ≤ w

theorem TxInput.move (h : TxInput slot p q r c m)
    (he : ∀ i, slot ≤ i → i < slot+4 → n i = m i) : TxInput slot p q r c n :=
  ⟨(he _ le_rfl (by omega)).trans h.src, (he _ (by omega) (by omega)).trans h.dst,
   (he _ (by omega) (by omega)).trans h.rows, (he _ (by omega) (by omega)).trans h.cols⟩

theorem txStep_run {i j : ℕ} (h : TxSpace slot p q r c s w)
    (hx : TxInput slot p q r c m) (hi : i < r) (hj : j < c)
    (hc : m 5 = (↑(i*c+j+1 : ℕ))) (hone : m 4 = 1)
    (hm : (m (p+(i*c+j))).natAbs ≤ w) :
    ∃ n, Run I l s w (txStep slot) m n 154 ∧ n 5 = (↑(i*c+j : ℕ)) ∧
      n (q+(j*r+i)) = m (p+(i*c+j)) ∧
      ∀ u, u < 5 ∨ 16 ≤ u → u ≠ q+(j*r+i) → n u = m u := by
  obtain ⟨hlo,hp,hq,hsp,hsq,_,hsw⟩ := h
  have hidx := block_lt hi hj
  have hout := block_lt hj hi
  have hdiv : (i*c+j)/c = i := by
    rw [Nat.mul_comm i c,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero]
  have hmod : (i*c+j)%c = j := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  have hm₁ : i ≤ i*c := by simpa using Nat.mul_le_mul_left i (show 1 ≤ c by omega)
  have hm₂ : j ≤ j*r := by simpa using Nat.mul_le_mul_left j (show 1 ≤ r by omega)
  have hc' : (c : ℤ) ≠ 0 := by omega
  let m₁ := Ram.set m 5 (↑(i*c+j : ℕ))
  let m₂ := Ram.set m₁ 6 (i : ℤ)
  let m₃ := Ram.set m₂ 7 (j : ℤ)
  let m₄ := Ram.set m₃ 7 (↑(j*r : ℕ))
  let m₅ := Ram.set m₄ 7 (↑(j*r+i : ℕ))
  let m₆ := Ram.set m₅ 8 (↑(p+(i*c+j) : ℕ))
  let m₇ := Ram.set m₆ 9 (m (p+(i*c+j)))
  let m₈ := Ram.set m₇ 8 (↑(q+(j*r+i) : ℕ))
  let m₉ := Ram.set m₈ (q+(j*r+i)) (m (p+(i*c+j)))
  have f₁ : Fixed 5 16 m m₁ := Fixed.update _ _ (by decide) (by decide)
  have f₂ : Fixed 5 16 m m₂ := f₁.trans (Fixed.update _ _ (by decide) (by decide))
  have f₃ : Fixed 5 16 m m₃ := f₂.trans (Fixed.update _ _ (by decide) (by decide))
  have f₄ : Fixed 5 16 m m₄ := f₃.trans (Fixed.update _ _ (by decide) (by decide))
  have f₅ : Fixed 5 16 m m₅ := f₄.trans (Fixed.update _ _ (by decide) (by decide))
  have f₆ : Fixed 5 16 m m₆ := f₅.trans (Fixed.update _ _ (by decide) (by decide))
  have f₇ : Fixed 5 16 m m₇ := f₆.trans (Fixed.update _ _ (by decide) (by decide))
  have f₈ : Fixed 5 16 m m₈ := f₇.trans (Fixed.update _ _ (by decide) (by decide))
  have h₁ : Run I l s w (.atom (.bin 5 .sub 5 4)) m m₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hc,hone]; omega) (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I l s w (.atom (.bin 6 .div 5 (slot+3))) m₁ m₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, show m₁ 5 = _ from set_same _ _ _, f₁.high (by omega : 16 ≤ slot+3),
        hx.cols, ite_eq_right hc', ← Int.natCast_ediv, hdiv])
      (by rw [Int.natAbs_natCast]; omega)
  have h₃ : Run I l s w (.atom (.bin 7 .mod 5 (slot+3))) m₂ m₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, show m₂ 5 = (↑(i*c+j : ℕ)) by simp [m₂,m₁,Ram.set],
        f₂.high (by omega : 16 ≤ slot+3), hx.cols, ite_eq_right hc', ← Int.natCast_emod, hmod])
      (by rw [Int.natAbs_natCast]; omega)
  have h₄ : Run I l s w (.atom (.bin 7 .mul 7 (slot+2))) m₃ m₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show m₃ 7 = _ from set_same _ _ _,f₃.high (by omega : 16 ≤ slot+2),
        hx.rows, Int.natCast_mul]) (by rw [Int.natAbs_natCast]; omega)
  have h₅ : Run I l s w (.atom (.bin 7 .add 7 6)) m₄ m₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m₄,m₃,m₂,Ram.set,Op.eval]) (by rw [Int.natAbs_natCast]; omega)
  have h₆ : Run I l s w (.atom (.bin 8 .add slot 5)) m₅ m₆ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,f₅.high (by omega : 16 ≤ slot),hx.src,
        show m₅ 5 = (↑(i*c+j : ℕ)) by simp [m₅,m₄,m₃,m₂,m₁,Ram.set], Int.natCast_add p])
      (by rw [Int.natAbs_natCast]; omega)
  have h₇ : Run I l s w (.atom (.load 9 8)) m₆ m₇ 16 :=
    run_load (by omega) (by omega) (by omega : p+(i*c+j)<s) (set_same _ _ _)
      (f₆.high (by omega)) hm
  have h₈ : Run I l s w (.atom (.bin 8 .add (slot+1) 7)) m₇ m₈ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,f₇.high (by omega : 16 ≤ slot+1),hx.dst,
        show m₇ 7 = (↑(j*r+i : ℕ)) by simp [m₇,m₆,m₅,Ram.set], Int.natCast_add q])
      (by rw [Int.natAbs_natCast]; omega)
  have h₉ : Run I l s w (.atom (.store 8 9)) m₈ m₉ 16 :=
    run_store (by omega) (by omega) (by omega : q+(j*r+i)<s) (set_same _ _ _)
      ((set_ne _ _ (by decide : 9 ≠ 8)).trans (set_same _ _ _)) hm
  refine ⟨m₉,.seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆
    (.seq h₇ (.seq h₈ (.seq h₉ .skip)))))))), ?_, set_same _ _ _, ?_⟩
  · rw [show m₉ 5 = m₈ 5 from set_ne _ _ (by omega)]
    simp [m₈,m₇,m₆,m₅,m₄,m₃,m₂,m₁,Ram.set]
  · exact fun i hi he => (set_ne _ _ he).trans (f₈ i hi)

theorem tx_loop (h : TxSpace slot p q r c s w) (hx : TxInput slot p q r c m)
    (hk : k ≤ r*c) (hc : m 5 = (k : ℤ)) (hone : m 4 = 1)
    (hv : Capped m p (r*c) w) :
    ∃ n, Run I l s w (.loop 5 (txStep slot)) m n (158*k+3) ∧
      (∀ i < r, ∀ j < c, i*c+j < k → n (q+(j*r+i)) = m (p+(i*c+j))) ∧
      (∀ u, u < 5 ∨ 16 ≤ u →
        (∀ i < r, ∀ j < c, i*c+j < k → u ≠ q+(j*r+i)) → n u = m u) := by
  have hlo := h.low
  have hp := h.src
  have hq := h.dst
  have hs := h.left
  induction k generalizing m with
  | zero => exact ⟨m, .stop (by omega) hc, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    have hpos : 0 < c := by by_contra hn; simp [Nat.eq_zero_of_not_pos hn] at hk
    obtain ⟨i,j,hj,he⟩ := split_index hpos (show k < r*c from hk)
    have hk' : k = i.val*c+j := he
    subst k
    obtain ⟨x,hr₁,hx₅,hout,hf⟩ := txStep_run (I := I) (l := l)
      h hx i.isLt hj hc hone (hv _ hk)
    have he : ∀ u < r*c, x (p+u) = m (p+u) := by
      intro u hu
      have hsep := h.disjoint.outside hu
      unfold Outside at hsep
      have hidx := block_lt hj i.isLt
      rw [Nat.mul_comm c r] at hidx
      exact hf _ (.inr (by omega)) (by omega)
    have hx' : TxInput slot p q r c x :=
      hx.move (fun u h₁ h₂ => hf u (.inr (by omega)) (by omega))
    obtain ⟨n,hr₂,hn,hg⟩ := ih hx' (by omega) hx₅
      ((hf 4 (by decide) (by omega)).trans hone) (hv.move he)
    have hrun := Run.next (by omega : 5 < s) (by omega : m 5 ≠ 0) hr₁ hr₂
    rw [show 158*(i.val*c+j+1)+3 = 154+(158*(i.val*c+j)+3)+4 by omega]
    refine ⟨n,hrun,?_,?_⟩
    · intro i' hi' j' hj' hk''
      by_cases heq : i'*c+j'=i.val*c+j
      · obtain ⟨rfl,rfl⟩ := block_inj hj' hj heq
        apply (hg _ (.inr (by omega)) ?_).trans hout
        intro u hu v hv hlt he'
        obtain ⟨h₁,h₂⟩ := block_inj i.isLt hu (Nat.add_left_cancel he')
        subst u v
        omega
      · exact (hn _ hi' _ hj' (by omega)).trans (he _ (block_lt hi' hj'))
    · intro u hu hw
      exact (hg _ hu (fun i hi j hj hh => hw i hi j hj (by omega))).trans
        (hf _ hu (hw _ i.isLt _ hj (by omega)))

theorem transpose_run (h : TxSpace slot p q r c s w) (hx : TxInput slot p q r c m)
    (hv : Capped m p (r*c) w) :
    ∃ n, Run I l s w (transpose slot) m n (39+158*(r*c)) ∧
      (∀ i < r, ∀ j < c, n (q+(j*r+i)) = m (p+(i*c+j))) ∧ Frame 4 q (c*r) m n := by
  have hlo := h.low
  have hp := h.src
  have hs := h.left
  have hw := h.limit
  let x := Ram.set m 4 1
  let y := Ram.set x 5 (↑(r*c : ℕ))
  have h₁ : Run I l s w (.atom (.const 4 1)) m x 16 :=
    run_const (by omega) (by change 1 ≤ w; omega)
  have h₂ : Run I l s w (.atom (.bin 5 .mul (slot+2) (slot+3))) x y 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, show x (slot+2) = _ from (set_ne _ _ (by omega)).trans hx.rows,
        show x (slot+3) = _ from (set_ne _ _ (by omega)).trans hx.cols, Int.natCast_mul])
      (by rw [Int.natAbs_natCast]; omega)
  have hf : Fixed 4 16 m y :=
    (Fixed.update _ _ (by decide : 4 ≤ 4) (by decide : 4 < 16)).trans
      (Fixed.update _ _ (by decide : 4 ≤ 5) (by decide : 5 < 16))
  have hinit : Run I l s w (line [.const 4 1, .bin 5 .mul (slot+2) (slot+3)]) m y 35 :=
    .seq h₁ (.seq h₂ .skip)
  have hy : TxInput slot p q r c y := hx.move (fun i hi _ => hf.high (by omega))
  obtain ⟨n,hr,hn,hg⟩ := tx_loop (I := I) (l := l) h hy le_rfl
    (set_same _ _ _) ((set_ne _ _ (by decide : 4 ≠ 5)).trans (set_same _ _ _))
    (hv.move (fun i _ => hf.high (by omega)))
  rw [show 39+158*(r*c) = 35+(158*(r*c)+3)+1 by omega]
  refine ⟨n,.seq hinit hr,fun i hi j hj => (hn _ hi _ hj (block_lt hi hj)).trans
    (hf.high (by omega)),?_⟩
  intro k hk ho
  apply (hg _ (by omega) ?_).trans (hf k hk)
  intro i hi j hj _
  have hidx := block_lt hj hi
  unfold Outside at ho
  omega

end Word3.Stream
