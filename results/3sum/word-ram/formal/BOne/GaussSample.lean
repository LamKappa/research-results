import BOne.GaussCross

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def score (i g : E) := -⟪g,i⟫
def bump (x : ℝ) := Real.exp (-x^2/2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[fun_prop] theorem score_cont (i : E) : Continuous (score i) := by unfold score;fun_prop

omit [FiniteDimensional ℝ E] in
@[fun_prop] theorem score_meas (i : E) : Measurable (score i) := (score_cont i).measurable

theorem bump_bounds (x : ℝ) : bump x ∈ Ioc (0:ℝ) 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (by nlinarith)⟩

@[fun_prop] theorem bump_cont : Continuous bump := by unfold bump;fun_prop

theorem bump_int {U : Type} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
    {b : U → ℝ} (hb : Measurable b) : Integrable (fun x => bump (b x)) μ :=
  bounded (bump_cont.measurable.comp hb) (c:=1) fun _ => by
    rw [Real.norm_of_nonneg (bump_bounds _).1.le]
    exact (bump_bounds _).2

theorem Mixture.bump_eval {U : Type} [MeasurableSpace U] {μ : Measure U}
    {w : ℝ} {b : U → ℝ} (D : Mixture μ w b) (t : ℝ) :
    (∫ g, bump (b g*t) ∂μ) = μ.real univ * kernel w (t^2) := by
  rw [←D.law _ (sq_nonneg _)]
  apply integral_congr_ae
  filter_upwards with g
  unfold bump
  ring_nf

theorem joint_mono {a b : ℝ} (h : a ≤ b) (x y : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ π) : jointProb a x y ≤ jointProb b x y := by
  rw [scalar_pair x y ⟨ha,h.trans hb⟩,scalar_pair x y ⟨ha.trans h,hb⟩,
    sector,sector,←intervalIntegral.integral_add_adjacent_intervals
      (angle_int 0 x y 0 a) (angle_int 0 x y a b)]
  exact add_le_add_right (le_add_of_nonneg_right (intervalIntegral.integral_nonneg h
    fun _ _ => (integrand_pos ..).le)) _

theorem angle_bound {a b : ℝ} (ha : a ∈ Icc (0:ℝ) π) (hb : b ∈ Icc (0:ℝ) π)
    (x y : ℝ) : |jointProb a x y - jointProb b x y| ≤ (2*π)⁻¹ * |a-b| := by
  rw [scalar_pair _ _ ha,scalar_pair _ _ hb,add_sub_add_left_eq_sub]
  exact sector_lip ..

end BOne.Gauss
