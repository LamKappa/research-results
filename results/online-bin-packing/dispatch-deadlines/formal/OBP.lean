import OBP.Lower
import OBP.FF

/-! Sharp deterministic competitive factors in the same prefix model. -/
namespace OBP

def Guarantee (A : Online) (r C : ℝ) : Prop :=
  ∀ xs : List Item, Valid xs → (cost A xs : ℝ) ≤ r * opt xs + C

theorem sharp : Lower ∧ Upper := ⟨lower, upper⟩

theorem no_smaller {A : Online} {r C : ℝ} (h : Guarantee A r C) : 16/7 ≤ r := by
  by_contra! hr
  obtain ⟨xs,hv,_,hx⟩ := lower A r C 1 hr
  exact hx.not_ge (h xs hv)

theorem attainable {A : Online} (h : IsFF A) {r : ℝ} (hr : 16/7 ≤ r) :
    Guarantee A r 0 := by
  intro xs hv
  linarith only [ff_upper A h xs hv,
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (opt xs))]

theorem absolute (r : ℝ) : (∃ A, Guarantee A r 0) ↔ 16/7 ≤ r :=
  ⟨fun ⟨_,h⟩ => no_smaller h, fun h => ⟨firstFit,attainable firstFit_isFF h⟩⟩

theorem asymptotic (r : ℝ) : (∃ A C, Guarantee A r C) ↔ 16/7 ≤ r :=
  ⟨fun ⟨_,_,h⟩ => no_smaller h, fun h => ⟨firstFit,0,attainable firstFit_isFF h⟩⟩

end OBP
