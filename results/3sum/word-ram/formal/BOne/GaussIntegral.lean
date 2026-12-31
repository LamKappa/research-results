import BOne.GaussFlux
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Differentiation at interior angles and evaluation of the resulting
total derivative, with an integrable bound independent of nearby angles. -/
variable {a m : ℝ}

theorem pdf_limit : Tendsto pdf atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (α:=ℝ) two_ne_zero).const_mul_atTop_of_neg
      (by norm_num : -(1:ℝ)/2 < 0))
  simpa only [mul_zero] using (he.const_mul constant).congr
    (f₂:=pdf) (by intro x;simp only [Function.comp_apply,pdf_eq,constant];ring_nf)

theorem weight_int : Integrable (fun x : ℝ => pdf x * |x|) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (-1:ℝ)<1)).const_mul constant
  refine h.norm.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ constant by unfold constant;positivity),
    abs_mul,Real.rpow_one,abs_of_pos (Real.exp_pos _),pdf_eq]
  unfold constant
  ring_nf

def dominating (m y x : ℝ) := (pdf x * |x| + |y| * pdf x)*constant/m^2
theorem bound_int (m y : ℝ) : Integrable (dominating m y) :=
  ((weight_int.add ((show Integrable pdf volume from integrable_gaussianPDFReal 0 1).const_mul
    |y|)).mul_const constant).div_const _

theorem joint_int (a y : ℝ) : Integrable (joint a y) := by
  apply (show Integrable pdf volume from integrable_gaussianPDFReal 0 1).mono'
    (joint_cont a y).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,joint,abs_of_nonneg
      (mul_nonneg (pdf_pos _).le (tail_bounds _).1)]
    exact mul_le_of_le_one_right (pdf_pos _).le (tail_bounds _).2

theorem bound_change (hm : 0 < m) (ha : m ≤ Real.sin a) (x y : ℝ) :
    ‖delta a y x‖ ≤ dominating m y x := by
  have h0 := pdf_pos x
  have ht : 0 ≤ constant := by unfold constant;positivity
  have hu : |x+y*Real.cos a| ≤ |x|+|y| := (abs_add_le ..).trans
    (add_le_add le_rfl (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
  rw [delta,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (Real.sin a)),
      abs_mul,abs_mul,abs_of_pos h0,abs_of_pos (pdf_pos _),dominating]
  rw [show (pdf x*|x|+|y| * pdf x)*constant=pdf x*constant*(|x|+|y|) by ring]
  exact div_le_div₀ (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left (pdf_upper _) h0.le) hu (abs_nonneg _) (by positivity))
    (by positivity) (pow_le_pow_left₀ hm.le ha _)

theorem node_limit (a y : ℝ) : Tendsto (node a y) atTop (𝓝 0) := by
  have ht := pdf_limit.mul_const constant
  rw [zero_mul] at ht
  have h1 : Tendsto (fun x => pdf x * pdf (cut a y x)) atTop (𝓝 0) := by
    exact squeeze_zero (fun x => mul_nonneg (pdf_pos _).le (pdf_pos _).le)
      (fun x => mul_le_mul_of_nonneg_left (pdf_upper _) (pdf_pos _).le) ht
  simpa only [neg_zero] using! h1.neg

theorem density_angle (ha : a ∈ Ioo (0:ℝ) π) (x y : ℝ) :
    HasDerivAt (fun t => ∫ u in Ioi x, joint t y u)
      (Real.exp (-radius a x y/2)/(2*π)) a := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  let m := Real.sin a/2
  have hm : 0 < m := half_pos hs
  let S := {u : ℝ | u ∈ Ioo 0 π ∧ m < Real.sin u}
  have hn : S ∈ 𝓝 a :=
    inter_mem (Ioo_mem_nhds ha.1 ha.2)
      ((Real.continuous_sin.tendsto a).eventually (lt_mem_nhds (half_lt_self hs)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun v t => joint v y t) (F':=fun v t => delta v y t)
    (bound:=dominating m y) (μ:=volume.restrict (Ioi x)) hn
    (Eventually.of_forall fun u => (joint_cont u y).aestronglyMeasurable) (joint_int _ _).integrableOn
    (delta_cont _ _).aestronglyMeasurable
    (Eventually.of_forall fun t u hu => bound_change hm hu.2.le t y)
    (bound_int m y).integrableOn (Eventually.of_forall fun t u hu => angle hu.1 t y)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=x)
    (fun t _ => derivative_x ha t y) h.1 (node_limit a y)
  rw [zero_sub,flux] at he
  exact he ▸ h.2

end BOne.Gauss
