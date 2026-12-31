import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! A midpoint bound on exponential pressure and the secant test. -/
variable {x y g a b c : ℝ} {f : ℝ → ℝ}

theorem log_bound (hg : 0 < g)
    (h : Real.exp (y/g) ≤ (1+Real.exp (x/g))/2) :
    4*g*(2*y-x) ≤ x^2 := by
  let z := x/(2*g)
  have hx : (1+Real.exp (x/g))/2 = Real.exp z * Real.cosh z := by
    rw [Real.cosh_eq,mul_div_assoc',mul_add,←Real.exp_add,←Real.exp_add,add_neg_cancel,Real.exp_zero,
      show z+z=x/g by dsimp [z];ring]
    ring
  have hb := (h.trans hx.le).trans
    (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq z) (Real.exp_pos _).le)
  rw [←Real.exp_add,Real.exp_le_exp] at hb
  dsimp [z] at hb
  field_simp at hb
  linarith only [hb]

theorem slope_step (h : ConvexOn ℝ (Ici 0) f) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    (f b-f a)*(c-b) ≤ (f c-f b)*(b-a) := by
  rcases hab.eq_or_lt with e|e
  · simp [e]
  rcases hbc.eq_or_lt with e'|e'
  · simp [e']
  have hs := h.slope_mono_adjacent ha ((ha.trans hab).trans hbc) e e'
  exact (div_le_div_iff₀ (sub_pos.mpr e) (sub_pos.mpr e')).mp hs

def seat (h v : ℝ) := (1+h)/(1+h*(1-v))
def moving (h w : ℝ) := (1+h)/(1+h*w)
def reach (h v w : ℝ) := max (seat h v) (moving h w)

variable {h v w : ℝ}
theorem seat_bounds (hh : 0 < h) (hv : v ∈ Icc (0:ℝ) 1) :
    1 ≤ seat h v ∧ seat h v ≤ 1+h*v := by
  have hp : 0 < 1+h*(1-v) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hh.le (sub_nonneg.mpr hv.2))
  rw [seat,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [mul_nonneg hh.le hv.1]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg h) hv.1) (sub_nonneg.mpr hv.2)]

theorem reach_bounds (hh : 0 < h) (hv : v ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w) :
    1 ≤ reach h v w ∧ reach h v w ≤ 1+h ∧ (1+h)-reach h v w ≤ h*(1+h)*w := by
  obtain ⟨hs,hu⟩ := seat_bounds hh hv
  have hp : 0 < 1+h*w := by positivity
  have hb : (1+h)*(1-h*w) ≤ moving h w := by
    rw [moving,le_div_iff₀ hp]
    linarith only [mul_nonneg (by positivity : 0 ≤ 1+h) (sq_nonneg (h*w))]
  have hm : moving h w ≤ 1+h := div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  exact ⟨hs.trans (le_max_left _ _),max_le (hu.trans (add_le_add le_rfl (mul_le_of_le_one_right hh.le hv.2))) hm,
    by unfold reach;linarith only [hb.trans (le_max_right (seat h v) _)]⟩

theorem capped (hh : 0 < h) (hv : v < 1) (hw : 1-v ≤ w) :
    reach h v w = seat h v := by
  apply max_eq_left
  exact div_le_div_of_nonneg_left (by positivity) (by have := sub_pos.mpr hv;positivity)
    (by gcongr)

theorem zero (hh : 0 < h) (hv : v ∈ Icc (0:ℝ) 1) : reach h v 0 = 1+h := by
  refine le_antisymm (reach_bounds hh hv le_rfl).2.1 (le_trans ?_ (le_max_right _ _))
  simp [moving]

end BOne.Gain
