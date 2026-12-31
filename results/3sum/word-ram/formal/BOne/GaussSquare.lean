import BOne.GaussSample
import BOne.GaussAxis

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Density at zero on rotating one score into an independent
Gaussian direction. The identity includes the change of variables
and its exact positive Jacobian. -/
variable {r v : ℝ}

theorem square_identity (hr : 0 < r) (hv : r^2=1-v^2) (s t : ℝ) :
    pdf t * bump ((s-t*v)/r) = bump s * pdf ((t-s*v)/r) := by
  rw [pdf_eq,pdf_eq,bump,bump,mul_assoc,mul_left_comm (exp _),←exp_add,←exp_add]
  congr 2
  field_simp
  linear_combination (s^2-t^2)*hv

theorem rotating (hr : 0 < r) (hv : r^2=1-v^2) (s : ℝ) :
    (∫ t, bump ((s-t*v)/r) ∂γ) = r*bump s := by
  rw [show γ=_ from real,integral_gaussianReal_eq_integral_smul (by norm_num)]
  change (∫ t, pdf t * bump ((s-t*v)/r)) = _
  simp_rw [square_identity hr hv]
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ:=volume) (fun t => pdf (t/r)) (s*v),
    Measure.integral_comp_div,abs_of_pos hr,smul_eq_mul]
  change bump s * (r * ∫ y, gaussianPDFReal 0 1 y) = _
  rw [integral_gaussianPDFReal_eq_one 0 (by norm_num),mul_one,mul_comm]

open OAI.LinearAlgebra.SpectralBooks
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Finset E) (e : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem aug_score (i g : E) (t v r : ℝ) :
    score (r⁻¹ • extend i v) (extend g t) = (score i g - t*v)/r := by
  simp only [score,real_inner_smul_right,extend_dot]
  rw [div_eq_mul_inv]
  ring

theorem ret_bill (hr : 0 < r) (hv : r^2=1-v^2) (i : E) :
    (∫ x, bump (score (r⁻¹ • extend i v) x) ∂bias (wall N) (ground e)) =
      r * ∫ g, bump (score i g) ∂bias N e := by
  rw [augmented N e (fun x => bump (score (r⁻¹ • extend i v) x)) (bump_cont.measurable.comp (score_meas _)) (R:=1) (fun x => by
    rw [Real.norm_of_nonneg (bump_bounds _).1.le];exact (bump_bounds _).2)]
  simp only [aug_score,rotating hr hv,integral_const_mul]

end BOne.Gauss
