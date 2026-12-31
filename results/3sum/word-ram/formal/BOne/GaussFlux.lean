import BOne.GaussTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! The overlap is parametrized by the supplementary angle. Its
derivative is the Gaussian density at the intersection of the two
threshold lines. We use coordinates with first marginal fixed. -/
def cut (a y x : ℝ) := (y+Real.cos a*x)/Real.sin a
def radius (a x y : ℝ) := x^2+cut a y x^2
def joint (a y x : ℝ) := pdf x * tail (cut a y x)
def delta (a y x : ℝ) := pdf x * pdf (cut a y x) * (x+y*Real.cos a) / Real.sin a^2
def node (a y x : ℝ) := -(pdf x * pdf (cut a y x))
def constant := (√(2*π))⁻¹

variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) π)

theorem radius_nn (a x y : ℝ) : 0 ≤ radius a x y := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem delta_cont (a y : ℝ) : Continuous (delta a y) := by
  have hc : Continuous (cut a y) := by unfold cut;fun_prop
  exact (((pdf_cont.mul (pdf_cont.comp hc)).mul (continuous_id.add continuous_const)).div_const _)

theorem joint_cont (a y : ℝ) : Continuous (joint a y) := by
  have hc : Continuous (cut a y) := by unfold cut;fun_prop
  exact pdf_cont.mul (tail_cont.comp hc)

theorem flux (a x y : ℝ) : -node a y x = Real.exp (-(radius a x y)/2)/(2*π) := by
  rw [node,neg_neg,pdf_eq,pdf_eq,radius,mul_mul_mul_comm,←Real.exp_add,
    show -x^2/2 + -(cut a y x)^2/2 = -(x^2+(cut a y x)^2)/2 by ring,
    ←sq,inv_pow,Real.sq_sqrt (by positivity)]
  ring

include ha
theorem cut_angle (x y : ℝ) :
    HasDerivAt (fun t => cut t y x) (-(x+y*Real.cos a)/Real.sin a^2) a := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hv := ((((Real.hasDerivAt_cos a).mul_const x).const_add y).div
    (Real.hasDerivAt_sin a) hs.ne')
  convert! hv using 1
  congr 1
  linarith only [congrArg (fun t => x*t) (Real.sin_sq_add_cos_sq a)]

theorem angle (x y : ℝ) : HasDerivAt (fun t => joint t y x) (delta a y x) a := by
  have hd := ((tail_deriv _).comp a (cut_angle ha x y)).const_mul (pdf x)
  convert! hd using 1
  rw [delta]
  ring

theorem derivative_x (x y : ℝ) : HasDerivAt (node a y) (delta a y x) x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hd : HasDerivAt (cut a y) (Real.cos a /Real.sin a) x := by
    simpa only [mul_one] using!
      ((((hasDerivAt_id' x).const_mul (Real.cos a)).const_add y).div_const (Real.sin a))
  have hb := ((pdf_deriv x).mul ((pdf_deriv _).comp x hd)).neg
  convert! hb using 1
  rw [delta,Function.comp_apply]
  have h : (x+y*Real.cos a)/Real.sin a^2 = x+cut a y x*(Real.cos a/Real.sin a) := by
    rw [cut]
    field_simp
    linarith only [congrArg (fun t => x*t) (Real.sin_sq_add_cos_sq a)]
  rw [mul_div_assoc,h]
  ring

end BOne.Gauss
