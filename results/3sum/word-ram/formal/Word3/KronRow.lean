import Word3.KronDot

/-! An entire column of the interleaved work vector, one R-by-R multiply. -/

namespace Word3.Kron

open Word3.Ram

variable {I m n : Store} {s w r R H V a b P q : ℕ} {M : Mat R}

structure Grid (M : Mat R) (s w a b P H V : ℕ) : Prop where
  input : Segment s a (R*P)
  temp : Segment s b (R*P)
  sep : Separate a b (R*P)
  coef : CoeffBound M H
  addr : s ≤ w
  coeffFit : H ≤ w
  dataFit : V ≤ w
  productFit : R*H*V ≤ w

def dotValue (M : Mat R) (m : Store) (a q : ℕ) (i : Fin R) :=
  ∑ j, M i j * m (a+(q*R+j.val))

theorem Grid.inputBlock (g : Grid M s w a b P H V) (hq : q < P) :
    Segment s (a+q*R) R := by
  have hh := Nat.mul_le_mul_right R hq
  rw [Nat.succ_mul, Nat.mul_comm P R] at hh
  obtain ⟨hl, hu⟩ := g.input
  exact ⟨by omega, by omega⟩

theorem block_cap (h : Capped m a (R*P) V) (hq : q < P) :
    Capped m (a+q*R) R V := by
  intro j hj
  rw [Nat.add_assoc]
  exact h _ (by rw [Nat.mul_comm R P]; exact block_lt hq hj)

theorem writeRow_run (i : Fin R) (hs : Segment s b (R*P)) (hsw : s ≤ w)
    (hq : q < P) (hb : m 3 = (b : ℤ)) (hp : m 8 = (P : ℤ))
    (hc : m 9 = (q : ℤ)) (hword : (m 10).natAbs ≤ w) :
    ∃ n, Run I r s w (writeRow i) m n 86 ∧
      n (b+(i.val*P+q)) = m 10 ∧
      ∀ k, k < 14 ∨ 16 ≤ k → k ≠ b+(i.val*P+q) → n k = m k := by
  have h₀ := hs.index (block_lt i.isLt hq)
  have hrs := hs.capacity
  have hR : i.val ≤ i.val*P := by
    simpa using Nat.mul_le_mul_left i.val (show 1 ≤ P by omega)
  let m₁ := Ram.set m 15 (i.val : ℤ)
  let m₂ := Ram.set m₁ 14 (↑(i.val*P : ℕ))
  let m₃ := Ram.set m₂ 14 (↑(i.val*P+q : ℕ))
  let m₄ := Ram.set m₃ 14 (↑(b+(i.val*P+q) : ℕ))
  let m₅ := Ram.set m₄ (b+(i.val*P+q)) (m 10)
  have h₁ : Run I r s w (.atom (.const 15 (i.val : ℤ))) m m₁ 16 :=
    run_nat (by omega) (by omega)
  have h₂ : Run I r s w (.atom (.bin 14 .mul 15 8)) m₁ m₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m₁, Ram.set, Op.eval, hp]) (by rw [Int.natAbs_natCast]; omega)
  have h₃ : Run I r s w (.atom (.bin 14 .add 14 9)) m₂ m₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m₂, m₁, Ram.set, Op.eval, hc]) (by rw [Int.natAbs_natCast]; omega)
  have h₄ : Run I r s w (.atom (.bin 14 .add 3 14)) m₃ m₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m₃, m₂, m₁, Ram.set, Op.eval, hb]) (by rw [Int.natAbs_natCast]; omega)
  have hf (k : ℕ) (hk : k < 14 ∨ 16 ≤ k) : m₄ k = m k :=
    (set_ne _ _ (by omega : k ≠ 14)).trans ((set_ne _ _ (by omega : k ≠ 14)).trans
      ((set_ne _ _ (by omega : k ≠ 14)).trans (set_ne _ _ (by omega : k ≠ 15))))
  have h₅ : Run I r s w (.atom (.store 14 10)) m₄ m₅ 16 :=
    run_store (by omega) (by omega) h₀ (set_same _ _ _) (hf _ (by decide)) hword
  exact ⟨m₅, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ .skip)))), set_same _ _ _,
    fun i hi he => (set_ne _ _ he).trans (hf i hi)⟩

theorem reassoc {x y z : Code} {l t : ℕ} {u : Store}
    (hx : Run I r s w (.seq x y) m n l) (hz : Run I r s w z n u t) :
    Run I r s w (.seq x (.seq y z)) m u (l+t+1) := by
  cases hx with
  | @seq _ _ _ _ _ x' y' hp hq =>
    rw [show x'+y'+1+t+1 = x'+(y'+t+1)+1 by omega]
    exact .seq hp (.seq hq hz)

theorem row_run (g : Grid M s w a b P H V) (hq : q < P)
    (hb : m 3 = (b : ℤ)) (hp : m 8 = (P : ℤ)) (h₉ : m 9 = (q : ℤ))
    (h₁₁ : m 11 = (↑(a+q*R : ℕ))) (hc : Capped m a (R*P) V) (i : Fin R) :
    ∃ n, Run I r s w (row M i) m n (104*R+105) ∧
      n (b+(i.val*P+q)) = dotValue M m a q i ∧ (n (b+(i.val*P+q))).natAbs ≤ R*H*V ∧
      ∀ k, k < 10 ∨ k = 11 ∨ 16 ≤ k → k ≠ b+(i.val*P+q) → n k = m k := by
  obtain ⟨x, hr, hv, hw, hf, hx⟩ := full_dot (I := I) (r := r)
    (g.inputBlock hq) g.addr g.coef g.coeffFit g.dataFit (block_cap hc hq) h₁₁ g.productFit i
  obtain ⟨n, ht, hn, hg⟩ := writeRow_run (I := I) (r := r) i g.temp g.addr hq
    ((hf.low (by decide : 3 < 10)).trans hb) ((hf.low (by decide : 8 < 10)).trans hp)
    ((hf.low (by decide : 9 < 10)).trans h₉) (hw.trans g.productFit)
  rw [show 104*R+105 = (104*R+18)+86+1 by omega]
  have hfull := reassoc hr ht
  refine ⟨n, hfull, ?_, by rwa [hn], ?_⟩
  · rw [hn, hv]
    simp only [dotValue, Nat.add_assoc]
  · intro k hk he
    apply (hg k (by omega) he).trans
    rcases hk with h | rfl | h
    · exact hf.low h
    · exact hx
    · exact hf.high h

theorem rowList_run (g : Grid M s w a b P H V) (hq : q < P)
    (hb : m 3 = (b : ℤ)) (hp : m 8 = (P : ℤ)) (h₉ : m 9 = (q : ℤ))
    (h₁₁ : m 11 = (↑(a+q*R : ℕ))) (hc : Capped m a (R*P) V)
    (is : List (Fin R)) (hnd : is.Nodup) :
    ∃ n, Run I r s w (rowList M is) m n ((104*R+106)*is.length+1) ∧
      (∀ i ∈ is, n (b+(i.val*P+q)) = dotValue M m a q i ∧
        (n (b+(i.val*P+q))).natAbs ≤ R*H*V) ∧
      (∀ k, k < 10 ∨ k = 11 ∨ 16 ≤ k →
        (∀ i ∈ is, k ≠ b+(i.val*P+q)) → n k = m k) := by
  induction is generalizing m with
  | nil => exact ⟨m, by simp only [rowList, List.length_nil, Nat.mul_zero, Nat.zero_add]; exact .skip,
      by simp, fun _ _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    obtain ⟨x, h₁, hx, hw, hf⟩ := row_run (I := I) (r := r) g hq hb hp h₉ h₁₁ hc i
    have hlo := g.temp.upper (i.val*P+q)
    have he (k : ℕ) (hk : k < 10 ∨ k = 11) : x k = m k := hf k (by omega) (by omega)
    have hsrc : ∀ j < R*P, x (a+j) = m (a+j) := by
      intro j hj
      have hout := g.sep.outside hj
      have hidx := block_lt i.isLt hq
      exact hf _ (.inr (.inr (g.input.upper _))) (by unfold Outside at hout; omega)
    obtain ⟨n, h₂, hn, hg⟩ := ih ((he _ (by decide)).trans hb) ((he _ (by decide)).trans hp)
      ((he _ (by decide)).trans h₉) ((he _ (by decide)).trans h₁₁) (hc.move hsrc) htail
    rw [List.length_cons, Nat.mul_succ,
      show (104*R+106)*is.length+(104*R+106)+1 =
        104*R+105+((104*R+106)*is.length+1)+1 by omega]
    refine ⟨n, .seq h₁ h₂, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hji
      · have hkeep : n (b+(j.val*P+q)) = x (b+(j.val*P+q)) := by
          apply hg _ (.inr (.inr hlo))
          intro l hl hh
          have heq := (block_inj hq hq (Nat.add_left_cancel hh)).1
          exact hnot ((Fin.ext heq).symm ▸ hl)
        rw [hkeep]
        exact ⟨hx, hw⟩
      · obtain ⟨hv, hbound⟩ := hn j hji
        refine ⟨hv.trans ?_, hbound⟩
        apply Finset.sum_congr rfl
        intro l _
        rw [hsrc _ (by rw [Nat.mul_comm R P]; exact block_lt hq l.isLt)]
    · intro k hk hne
      exact (hg _ hk (fun j hj => hne _ (List.mem_cons_of_mem _ hj))).trans
        (hf _ hk (hne _ (by simp)))

end Word3.Kron
