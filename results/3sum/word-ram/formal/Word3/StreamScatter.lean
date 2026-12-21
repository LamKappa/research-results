import Word3.StreamPad
import Word3.BucketBuild

/-!
Dense input loading. The reader supplies an unsorted batch of relative
addresses and signed values. Clearing and every read-modify-write are charged.
Any number of records may share an address, including cancellation to zero.
-/

namespace Word3.Stream.Scatter
open Word3.Ram Word3.Kron Word3.Trie.Batch

def addRecord : Code := line [
  .bin 4 .sub 4 28,
  .bin 5 .add 4 4,
  .bin 5 .add 2 5,
  .load 6 5,
  .bin 5 .add 5 28,
  .load 7 5,
  .load 8 6,
  .bin 8 .add 8 7,
  .store 6 8]

def load : Code :=
  .seq (line [.const 28 1, .const 19 97, .bin 20 .sub 2 19])
    (.seq (wipe 19) (.seq (.atom (.copy 4 3)) (.loop 4 addRecord)))

def loadTime (top count : ℕ) := 113 + 56*(top-97) + 158*count

structure Space (s w top count W : ℕ) : Prop where
  low : 97 ≤ top
  words : top+2*count ≤ s
  short : s ≤ w
  value : W ≤ w
  mass : count*W ≤ w

structure Good (top count W : ℕ) (code : ℕ → ℕ) (val : ℕ → ℤ) : Prop where
  range : ∀ i < count, 97 ≤ code i ∧ code i < top
  bound : ∀ i < count, (val i).natAbs ≤ W

def Written (top count : ℕ) (code : ℕ → ℕ) (val : ℕ → ℤ) (k : ℕ) (m : Store) :=
  ∀ i, 97 ≤ i → i < top → m i = amount count code val k i

variable {I m n : Store} {s w l top count W k : ℕ} {code : ℕ → ℕ} {val : ℕ → ℤ}

theorem amount_bound (h : Space s w top count W) (g : Good top count W code val)
    (k z : ℕ) : (amount count code val k z).natAbs ≤ w := by
  unfold amount
  apply (Int.natAbs_sum_le _ _).trans
  have hsum := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin count))
    (fun i => (if k ≤ i.val ∧ code i.val = z then val i.val else 0).natAbs) W (by
      intro i _
      split
      · exact g.bound i.val i.isLt
      · exact Nat.zero_le _)
  simp only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  exact hsum.trans h.mass

theorem step_run (h : Space s w top count W) (g : Good top count W code val)
    (hsrc : m 2 = (top : ℤ)) (hcnt : m 4 = (↑(k+1 : ℕ))) (hone : m 28 = 1)
    (hi : Installed m top count code val) (hwr : Written top count code val (k+1) m)
    (hk : k < count) :
    ∃ n, Run I l s w addRecord m n 154 ∧ n 4 = (k : ℤ) ∧
      Written top count code val k n ∧
      (∀ i, i < 4 ∨ i = 28 ∨ top ≤ i → n i = m i) := by
  have hlo := h.low
  have hwords := h.words
  have hshort := h.short
  obtain ⟨hc,hv⟩ := hi k hk
  obtain ⟨h₀,h₁⟩ := g.range k hk
  have hread : (m (code k)).natAbs ≤ w := by
    rw [hwr _ h₀ h₁]; exact amount_bound h g _ _
  have hvalue : (m (code k)+val k).natAbs ≤ w := by
    have hu := amount_bound h g k (code k)
    rw [amount_step hk,ite_eq_left rfl,← hwr _ h₀ h₁] at hu
    exact hu
  let z₁ := Ram.set m 4 (k : ℤ)
  let z₂ := Ram.set z₁ 5 (↑(2*k : ℕ))
  let z₃ := Ram.set z₂ 5 (↑(top+2*k : ℕ))
  let z₄ := Ram.set z₃ 6 (code k : ℤ)
  let z₅ := Ram.set z₄ 5 (↑(top+2*k+1 : ℕ))
  let z₆ := Ram.set z₅ 7 (val k)
  let z₇ := Ram.set z₆ 8 (m (code k))
  let z₈ := Ram.set z₇ 8 (m (code k)+val k)
  let z₉ := Ram.set z₈ (code k) (m (code k)+val k)
  have f₁ : Fixed 4 9 m z₁ := Fixed.update _ _ (by decide) (by decide)
  have f₂ : Fixed 4 9 m z₂ := f₁.trans (Fixed.update _ _ (by decide) (by decide))
  have f₃ : Fixed 4 9 m z₃ := f₂.trans (Fixed.update _ _ (by decide) (by decide))
  have f₄ : Fixed 4 9 m z₄ := f₃.trans (Fixed.update _ _ (by decide) (by decide))
  have f₅ : Fixed 4 9 m z₅ := f₄.trans (Fixed.update _ _ (by decide) (by decide))
  have f₆ : Fixed 4 9 m z₆ := f₅.trans (Fixed.update _ _ (by decide) (by decide))
  have f₇ : Fixed 4 9 m z₇ := f₆.trans (Fixed.update _ _ (by decide) (by decide))
  have f₈ : Fixed 4 9 m z₈ := f₇.trans (Fixed.update _ _ (by decide) (by decide))
  have r₁ : Run I l s w (.atom (.bin 4 .sub 4 28)) m z₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hcnt,hone]; omega) (by rw [Int.natAbs_natCast]; omega)
  have r₂ : Run I l s w (.atom (.bin 5 .add 4 4)) z₁ z₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show z₁ 4 = _ from set_same _ _ _,Nat.two_mul, Int.natCast_add])
      (by rw [Int.natAbs_natCast]; omega)
  have r₃ : Run I l s w (.atom (.bin 5 .add 2 5)) z₂ z₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,f₂.low (by decide : 2 < 4),hsrc,show z₂ 5 = _ from set_same _ _ _,
        Int.natCast_add]) (by rw [Int.natAbs_natCast]; omega)
  have r₄ : Run I l s w (.atom (.load 6 5)) z₃ z₄ 16 :=
    run_load (by omega) (by omega) (by omega : top+2*k < s)
      (set_same _ _ _) ((f₃.high (by omega)).trans hc) (by rw [Int.natAbs_natCast]; omega)
  have r₅ : Run I l s w (.atom (.bin 5 .add 5 28)) z₄ z₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show z₄ 5 = _ from (set_ne _ _ (by decide : 5 ≠ 6)).trans (set_same _ _ _),
        f₄.high (by decide : 9 ≤ 28),hone,Int.natCast_add _ 1]; simp)
      (by rw [Int.natAbs_natCast]; omega)
  have r₆ : Run I l s w (.atom (.load 7 5)) z₅ z₆ 16 :=
    run_load (by omega) (by omega) (by omega : top+2*k+1 < s) (set_same _ _ _)
      ((f₅.high (by omega)).trans hv) ((g.bound _ hk).trans h.value)
  have hptr : z₆ 6 = (code k : ℤ) := by simp [z₆,z₅,z₄,Ram.set]
  have r₇ : Run I l s w (.atom (.load 8 6)) z₆ z₇ 16 :=
    run_load (by omega) (by omega) (by omega : code k < s)
      hptr (f₆.high (by omega)) hread
  have r₈ : Run I l s w (.atom (.bin 8 .add 8 7)) z₇ z₈ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₇,z₆,Ram.set,Op.eval]) hvalue
  have r₉ : Run I l s w (.atom (.store 6 8)) z₈ z₉ 16 :=
    run_store (by omega) (by omega) (by omega : code k < s)
      (by simp [z₈,z₇,Ram.set,hptr]) (set_same _ _ _) hvalue
  refine ⟨z₉,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ (.seq r₆ (.seq r₇ (.seq r₈
    (.seq r₉ .skip)))))))), ?_,?_,?_⟩
  · rw [show z₉ 4 = z₈ 4 from set_ne _ _ (by omega)]
    simp [z₈,z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set]
  · intro i hi hj
    rw [amount_step hk]
    by_cases he : code k = i
    · subst i
      rw [ite_eq_left rfl,← hwr _ h₀ h₁]
      exact set_same _ _ _
    · rw [ite_eq_right he,← hwr _ hi hj]
      exact (set_ne _ _ (Ne.symm he)).trans (f₈.high (by omega))
  · intro i hi
    exact (set_ne _ _ (by omega : i ≠ code k)).trans (f₈ _ (by omega))

end Word3.Stream.Scatter
