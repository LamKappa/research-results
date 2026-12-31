import BOne.FilmShare

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Thin lower bound by one quadratic integral cut, including a
one-coordinate pivot. -/
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] (p : I) {k : ℕ}
def others := (univ : Finset I).erase p
def selected (K : Type) [Field K] (x : Option I → Fin k) : K :=
  if (∑ i ∈ others p, (x (some i)).val) = (others p).card * (x none).val then 1 else 0

variable (K) in
theorem select_le : Tensor.array (selected p (k:=k) K) ≤ polynomial K (thin p k) := by
  let L := thin p k
  let g : (s : Option I) → Fin k → leg L s
    | some i,a => ⟨if i=p then 0 else a.val,by
        simp only [length,L,thin];split <;> simp_all⟩
    | none,a => ⟨(others p).card*a.val,by
        rw [length,thin_sum]
        exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ a.isLt.le)⟩
  refine Raw.Restricts.pullback g ?_
  intro x
  change (Option I → Fin k) at x
  erw [Raw.coeff_ofTable,Raw.coeff_ofTable]
  change selected p K x = entry K L (fun i => g i (x i))
  have e : ∑ i, (g (some i) (x (some i))).val =
      ∑ i ∈ others p, (x (some i)).val := by
    rw [←sum_erase_add _ _ (mem_univ p)]
    simp only [g,↓reduceIte,add_zero]
    exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  unfold entry
  rw [e]
  rfl

def square : (i : Option I) → Fin k → ℤ
  | none,t => - ((others p).card:ℤ) * (t.val:ℤ)^2
  | some i,t => if i=p then 0 else (t.val:ℤ)^2

theorem penalty_square {x : Option I → Fin k} (hne : selected p K x ≠ 0) :
    (∑ i, square p i (x i)) =
    ∑ i ∈ others p, ((x (some i)).val-(x none).val:ℤ)^2 := by
  have hu : ∑ i ∈ others p, ((x (some i)).val:ℤ) =
      (others p).card*((x none).val:ℤ) := by
    unfold selected at hne
    split at hne
    · rename_i h
      exact_mod_cast h
    exact False.elim (hne rfl)
  rw [Fintype.sum_option, ←sum_erase_add _ _ (mem_univ p)]
  have he : ∑ i ∈ others p, square p (some i) (x (some i)) =
      ∑ i ∈ others p, ((x (some i)).val:ℤ)^2 :=
    sum_congr rfl (fun _ hi => ite_eq_right (mem_erase.mp hi).1)
  change _ + ((∑ i ∈ others p, _) + _) = _
  rw [he]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,
    nsmul_eq_mul,hu,square,↓reduceIte]
  ring

theorem agrees {x : Option I → Fin k} :
    grade (square p) (selected p K) x =
      if ∀ i ∈ others p, x (some i) = x none then 1 else 0 := by
  by_cases hx : ∀ i ∈ others p, x (some i) = x none
  · have he : selected p K x = 1 := by
      unfold selected
      rw [sum_congr rfl (g:=fun _ => (x none).val) (fun i hi => congrArg Fin.val (hx i hi)),
        sum_const,smul_eq_mul,ite_eq_left rfl]
    rw [grade, penalty_square p (show selected p K x ≠ 0 by rw [he];exact one_ne_zero)]
    rw [ite_eq_left (sum_eq_zero (fun i hi => by rw [hx i hi];simp)),ite_eq_left hx,he]
  rw [ite_eq_right hx,grade]
  by_cases hz : selected p K x = 0
  · simp [hz]
  rw [penalty_square p hz]
  apply ite_eq_right
  intro h
  apply hx
  intro i hi
  have hq := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h i hi
  have e := sub_eq_zero.mp (sq_eq_zero_iff.mp hq)
  exact Fin.ext (by exact_mod_cast e)

end BOne.Filtration
