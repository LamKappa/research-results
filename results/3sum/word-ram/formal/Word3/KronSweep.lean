import Word3.KronRow

/-! All least-significant digits transformed once, written in rotated order. -/

namespace Word3.Kron

open Word3.Ram

variable {I m n : Store} {s w r R H V a b P q ptr k : ℕ} {M : Mat R}

theorem group_run (g : Grid M s w a b P H V) (hq : q < P)
    (hptr : ptr < 4) (ha : m ptr = (a : ℤ)) (hb : m 3 = (b : ℤ))
    (h₅ : m 5 = 1) (h₆ : m 6 = (R : ℤ)) (h₈ : m 8 = (P : ℤ))
    (h₉ : m 9 = (↑(q+1 : ℕ))) (hc : Capped m a (R*P) V) (hR : 0 < R) :
    ∃ n, Run I r s w (group ptr M) m n (rowsCost R+53) ∧
      n 9 = (q : ℤ) ∧
      (∀ i : Fin R, n (b+(i.val*P+q)) = dotValue M m a q i ∧
        (n (b+(i.val*P+q))).natAbs ≤ R*H*V) ∧
      (∀ i, i < 9 ∨ 16 ≤ i → (∀ j : Fin R, i ≠ b+(j.val*P+q)) → n i = m i) := by
  have hs := g.input.capacity
  have hs' := (g.inputBlock hq).2
  have hw := g.addr
  have hle : q ≤ q*R := by simpa using Nat.mul_le_mul_left q hR
  let m₁ := Ram.set m 9 (q : ℤ)
  let m₂ := Ram.set m₁ 11 (↑(q*R : ℕ))
  let m₃ := Ram.set m₂ 11 (↑(a+q*R : ℕ))
  have h₁ : Run I r s w (.atom (.bin 9 .sub 9 5)) m m₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, h₅, h₉]; omega) (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I r s w (.atom (.bin 11 .mul 9 6)) m₁ m₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m₁, Ram.set, Op.eval, h₆]) (by rw [Int.natAbs_natCast]; omega)
  have hpa : m₂ ptr = (a : ℤ) := (set_ne _ _ (by omega : ptr ≠ 11)).trans
    ((set_ne _ _ (by omega : ptr ≠ 9)).trans ha)
  have h₃ : Run I r s w (.atom (.bin 11 .add ptr 11)) m₂ m₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hpa, show m₂ 11 = _ from set_same _ _ _, Int.natCast_add])
      (by rw [Int.natAbs_natCast]; omega)
  have hf : Fixed 9 16 m m₃ :=
    (Fixed.update _ _ (by decide : 9 ≤ 9) (by decide : 9 < 16)).trans
      ((Fixed.update _ _ (by decide : 9 ≤ 11) (by decide : 11 < 16)).trans
        (Fixed.update _ _ (by decide : 9 ≤ 11) (by decide : 11 < 16)))
  have hq' : m₃ 9 = (q : ℤ) := by simp [m₃, m₂, m₁, Ram.set]
  have hstart : Run I r s w (line [.bin 9 .sub 9 5, .bin 11 .mul 9 6, .bin 11 .add ptr 11])
      m m₃ 52 := .seq h₁ (.seq h₂ (.seq h₃ .skip))
  obtain ⟨z, hr, hz, hg⟩ := rowList_run (I := I) (r := r) g hq
    ((hf.low (by decide : 3 < 9)).trans hb) ((hf.low (by decide : 8 < 9)).trans h₈)
    hq' (set_same _ _ _)
    (hc.move (fun i _ => hf.high (g.input.upper i))) (List.finRange R) (List.nodup_finRange R)
  rw [List.length_finRange] at hr
  rw [show rowsCost R+53 = 52+((104*R+106)*R+1)+1 by unfold rowsCost; omega]
  refine ⟨z, .seq hstart hr, ?_, ?_, ?_⟩
  · have hb' := g.temp.1
    exact (hg 9 (by decide) (by intro i _; omega)).trans hq'
  · intro i
    obtain ⟨hv, hw⟩ := hz i (List.mem_finRange _)
    refine ⟨hv.trans ?_, hw⟩
    apply Finset.sum_congr rfl
    intro j _
    rw [hf.high (g.input.upper _)]
  · exact fun i hi hne => (hg i (by omega) (fun j _ => hne j)).trans (hf i hi)

theorem group_loop (g : Grid M s w a b P H V) (hk : k ≤ P)
    (hptr : ptr < 4) (ha : m ptr = (a : ℤ)) (hb : m 3 = (b : ℤ))
    (h₅ : m 5 = 1) (h₆ : m 6 = (R : ℤ)) (h₈ : m 8 = (P : ℤ))
    (h₉ : m 9 = (k : ℤ)) (hc : Capped m a (R*P) V) (hR : 0 < R) :
    ∃ n, Run I r s w (.loop 9 (group ptr M)) m n (k*(rowsCost R+57)+3) ∧
      (∀ i : Fin R, ∀ q < k, n (b+(i.val*P+q)) = dotValue M m a q i ∧
        (n (b+(i.val*P+q))).natAbs ≤ R*H*V) ∧
      (∀ i, i < 9 ∨ 16 ≤ i →
        (∀ j : Fin R, ∀ q < k, i ≠ b+(j.val*P+q)) → n i = m i) := by
  have hs := g.input.capacity
  induction k generalizing m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨m, .stop (by omega) h₉, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨x, h₁, h₉', hx, hf⟩ := group_run (I := I) (r := r)
      g hk hptr ha hb h₅ h₆ h₈ h₉ hc hR
    have hlo : ∀ i < 9, x i = m i := by
      intro i hi
      have h := g.temp.1
      exact hf i (.inl hi) (by intro j; omega)
    have hsrc : ∀ i < R*P, x (a+i) = m (a+i) := by
      intro i hi
      apply hf _ (.inr (g.input.upper i))
      intro j
      have ho := g.sep.outside hi
      have hj := block_lt j.isLt hk
      unfold Outside at ho
      omega
    obtain ⟨n, h₂, hn, hg⟩ := ih (by omega)
      ((hlo _ (by omega)).trans ha) ((hlo _ (by omega)).trans hb)
      ((hlo _ (by omega)).trans h₅) ((hlo _ (by omega)).trans h₆)
      ((hlo _ (by omega)).trans h₈) h₉' (hc.move hsrc)
    have ht := Run.next (by omega : 9 < s) (by omega : m 9 ≠ 0) h₁ h₂
    rw [Nat.succ_mul,
      show k*(rowsCost R+57)+(rowsCost R+57)+3 =
        (rowsCost R+53)+(k*(rowsCost R+57)+3)+4 by omega]
    refine ⟨n, ht, ?_, ?_⟩
    · intro i q hq
      by_cases he : q = k
      · subst q
        have hz : n (b+(i.val*P+k)) = x (b+(i.val*P+k)) := by
          apply hg _ (.inr (g.temp.upper _))
          intro j q hq' hh
          have hv := (block_inj hk (show q < P by omega) (Nat.add_left_cancel hh)).2
          omega
        rw [hz]
        exact hx i
      · obtain ⟨hv, hbound⟩ := hn i q (by omega)
        refine ⟨hv.trans ?_, hbound⟩
        apply Finset.sum_congr rfl
        intro j _
        rw [hsrc _ (by rw [Nat.mul_comm R P]; exact block_lt (by omega) j.isLt)]
    · intro i hi hne
      exact (hg _ hi (fun j q hq => hne _ _ (by omega))).trans
        (hf _ hi (fun j => hne _ _ (by omega)))

theorem sweep_run (g : Grid M s w a b P H V) (hR : 0 < R) (hptr : ptr < 4)
    (ha : m ptr = (a : ℤ)) (hb : m 3 = (b : ℤ))
    (h₅ : m 5 = 1) (h₆ : m 6 = (R : ℤ)) (h₈ : m 8 = (P : ℤ))
    (hc : Capped m a (R*P) V) :
    ∃ n, Run I r s w (sweep ptr M) m n (20+P*(rowsCost R+57)) ∧
      Rotated M P m a n b ∧ Capped n b (R*P) (R*H*V) ∧ Frame 9 b (R*P) m n := by
  have hs := g.input.capacity
  have hw : P ≤ w := by
    have h' : P ≤ R*P := by simpa using Nat.mul_le_mul_right P hR
    have h := g.input.2
    exact le_trans (by omega : P ≤ s) g.addr
  let x := Ram.set m 9 (P : ℤ)
  have h₁ : Run I r s w (.atom (.copy 9 8)) m x 16 :=
    run_copy (by omega) (by omega) h₈ (by rwa [Int.natAbs_natCast])
  have hf : Fixed 9 16 m x := Fixed.update _ _ (by decide) (by decide)
  obtain ⟨n, h₂, hn, hg⟩ := group_loop (I := I) (r := r) g (le_refl P) hptr
    ((hf.low (by omega : ptr < 9)).trans ha) ((hf.low (by decide : 3 < 9)).trans hb)
    ((hf.low (by decide : 5 < 9)).trans h₅) ((hf.low (by decide : 6 < 9)).trans h₆)
    ((hf.low (by decide : 8 < 9)).trans h₈) (set_same _ _ _)
    (hc.move (fun i _ => hf.high (g.input.upper i))) hR
  rw [show 20+P*(rowsCost R+57) = 16+(P*(rowsCost R+57)+3)+1 by omega]
  refine ⟨n, .seq h₁ h₂, ?_, ?_, ?_⟩
  · intro i q hq
    apply (hn i q hq).1.trans
    apply Finset.sum_congr rfl
    intro j _
    rw [hf.high (g.input.upper _)]
  · intro i hi
    have hp : 0 < P := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hi
    obtain ⟨j, q, hq, rfl⟩ := split_index hp hi
    exact (hn j q hq).2
  · intro i hi ho
    apply (hg i hi ?_).trans (hf i hi)
    intro j q hq
    have hj := block_lt j.isLt hq
    unfold Outside at ho
    omega

end Word3.Kron
