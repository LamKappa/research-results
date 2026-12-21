import Word3.OrbitScoreSize

/-!
Putting the same code in independent blocks. The shift is one linear map
on the whole direct binary coordinate. Both estimates apply to all its
nonzero subfamilies, while the completion count holds pointwise.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit.Shifts
open Finset
open scoped BigOperators Classical

variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G]
    {k n : ℕ} (D : Design G k) (R : Rows I n k)

def action (R : Rows I n k) : Binary n →ₗ[ZMod 2] (I → Shift k) where
  toFun g i := matrix (R i) g
  map_add' _ _ := funext fun i => map_add (matrix (R i)) _ _
  map_smul' _ _ := funext fun i => map_smul (matrix (R i)) _ _

def charge (a : ℝ) (S : Finset (Binary n)) :=
  ∑ g ∈ S, a ^ weight g * 𝔼 t : (I → Tag k), a ^ totalCount D R g t

theorem charge_le {a : ℝ} (ha : 0 ≤ a) {S : Finset (Binary n)} (hs : 0 ∉ S) :
    charge D R a S ≤ objective D a R := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro g hg
    exact mem_erase.mpr ⟨fun he => hs (he ▸ hg),mem_univ _⟩
  · intro g _ _
    exact mul_nonneg (pow_nonneg ha _) (avg_nonneg fun _ => pow_nonneg ha _)

theorem subset_bounds (h : Simultaneous D R) {S : Finset (Binary n)} (hs : 0 ∉ S) :
    charge D R (1/2) S ≤ 2 * ((3/2:ℝ)^n * moment (1/2) D ^ Fintype.card I) ∧
    charge D R 2 S ≤ 2 * ((3:ℝ)^n * moment 2 D ^ Fintype.card I) :=
  ⟨(charge_le D R (by norm_num) hs).trans h.1,(charge_le D R (by norm_num) hs).trans h.2⟩

variable [DecidableEq G] (g : Binary n) (t : I → Tag k)

def oldLayout (i : I) := D.2 (t i)
def newLayout (i : I) := D.2 (t i + (action R g i).2)
def offset (i : I) := displacement D (action R g i).1

abbrev FreeStrings :=
  (∀ i, Remainder (oldLayout D t i) (newLayout D R g t i) (offset D R g i))

abbrev CompatibleStrings :=
  (∀ i, Given (oldLayout D t i) (newLayout D R g t i) (offset D R g i))

omit [DecidableEq I] [DecidableEq G] in
theorem count_sum :
    (∑ i, J (oldLayout D t i) (newLayout D R g t i) (offset D R g i)) =
    totalCount D R g t := rfl

theorem free_count : Fintype.card (FreeStrings D R g t) = 2 ^ totalCount D R g t := by
  rw [Fintype.card_pi]
  simp_rw [remainder_count,prod_pow_eq_pow_sum,count_sum]

omit [DecidableEq I] [DecidableEq G] in
private theorem exponent_sum :
    (∑ i, (4*Fintype.card G - J (oldLayout D t i) (newLayout D R g t i) (offset D R g i))) =
    4*Fintype.card G*Fintype.card I - totalCount D R g t := by
  have hle (i : I) : J (oldLayout D t i) (newLayout D R g t i) (offset D R g i) ≤
      4*Fintype.card G := count_le D (action R g i) (t i)
  rw [←count_sum,←Nat.add_sub_cancel (∑ i,
    (4*Fintype.card G - J (oldLayout D t i) (newLayout D R g t i) (offset D R g i)))
      (∑ i, J (oldLayout D t i) (newLayout D R g t i) (offset D R g i))]
  congr 1
  rw [←sum_add_distrib]
  simp only [Nat.sub_add_cancel (hle _),sum_const,card_univ,smul_eq_mul]
  ring

theorem compatible_strings_count :
    Fintype.card (CompatibleStrings D R g t) =
      2 ^ (4*Fintype.card G*Fintype.card I - totalCount D R g t) := by
  rw [Fintype.card_pi]
  simp_rw [compatible_count,prod_pow_eq_pow_sum,exponent_sum]

variable {H A B : Type*} [DecidableEq H] [DecidableEq A] [DecidableEq B]
    (p : ℕ) [Fact p.Prime] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]
    (P : G → H) (C : G × Slot → A) (U : G × Slot → B)

theorem numeric_tuples_count :
    (Fintype.piFinset (fun i => compatible p P C U
      (oldLayout D t i) (newLayout D R g t i) (offset D R g i))).card ≤
        2 ^ (4*Fintype.card G*Fintype.card I - totalCount D R g t) := by
  rw [Fintype.card_piFinset, ← exponent_sum D R g t, ←prod_pow_eq_pow_sum]
  exact prod_le_prod fun _ _ => compatible_numeric _ _ _ _ _ _ _

end Word3.Orbit.Shifts
