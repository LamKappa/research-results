import BOne.FilmPairs

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Splitting inputs into two digits with an arbitrary common radix.
The output combines both digits and need not be carry-free. -/
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  [Nonempty I] {m : ℕ} {B C : I → ℕ}

theorem split_digits (K : Type) [Field K] (hm : 0 < m) (h : ∀ i, C i ≤ m*B i) :
    polynomial K C ≤ polynomial K (fun _ => m) * polynomial K B := by
  let A : I → ℕ := fun _ => m
  let split (i : I) (x : Fin (C i)) : Fin m × Fin (B i) :=
    (⟨x.val%m,Nat.mod_lt _ hm⟩,⟨x.val/m,(Nat.div_lt_iff_lt_mul hm).mpr
      ((x.isLt.trans_le (h i)).trans_eq (Nat.mul_comm _ _))⟩)
  let act : ∀ s, leg C s → SitePair A B s → K
    | none,j,x => if x.1.val + m*x.2.val = j.val then 1 else 0
    | some i,j,x => if split i j = x then 1 else 0
  refine restrict_pair A B K (entry K C) act ?_
  intro x
  let z : Vector A B := fun i => split i (x (some i))
  rw [Fintype.sum_eq_single z]
  · have h1 : ∀ i, act (some i) (x (some i)) (z i) = 1 :=
      fun _ => ite_eq_left rfl
    simp only [h1,prod_const_one,mul_one]
    change entry K C x = if (∑ i, (z i).1.val) + m*(∑ i,(z i).2.val) = (x none).val
      then (1:K) else 0
    have hd : (∑ i, (z i).1.val) + m*(∑ i,(z i).2.val) =
        ∑ i, (x (some i)).val := by
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.mod_add_div _ _
    rw [hd]
    rfl
  intro y hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (ite_eq_right (Ne.symm hi)))

end BOne.Filtration
