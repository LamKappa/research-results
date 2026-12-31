import BOne.GaussMix
import OAI.LinearAlgebra.SpectralBooks.Width

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Biased Gaussian bias on a horizontal sign cell. Its mass is
not normalized, so it is defined on empty cells as well. -/
open OAI.LinearAlgebra.SpectralBooks
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Finset E) (e : E)

def cone (x : E) :=
  (normalConeAtZero N).indicator (fun u => √(2*π)*max ⟪u,e⟫ 0) x

omit [FiniteDimensional ℝ E] in
theorem cone_meas : Measurable (cone N e) :=
  Measurable.indicator (by fun_prop) (measurableSet_normalConeAtZero _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cone_nn (x : E) : 0 ≤ cone N e x :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (sqrt_nonneg _) (le_max_right ..)) _

theorem cone_int : Integrable (cone N e) (stdGaussian E) := by
  have h : Integrable (fun x : E => ⟪x,e⟫) (stdGaussian E) :=
    IsGaussian.integrable_fun_id.inner_const e
  exact (h.pos_part.const_mul _).indicator (measurableSet_normalConeAtZero _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cone_hom : Homogeneous (cone N e) := by
  intro r hr u
  have he : r • u ∈ normalConeAtZero N ↔ u ∈ normalConeAtZero N := by
    simp only [normalConeAtZero,Set.mem_ofPred_eq,real_inner_smul_left,
      show ∀ t : ℝ, r*t ≤ 0 ↔ t ≤ 0 from fun t => by simpa using (mul_le_mul_iff_right₀ hr : r*t ≤ r*0 ↔ t ≤ 0)]
  simp only [cone,Set.indicator,he,real_inner_smul_left]
  split
  · rw [mul_left_comm r, mul_max_of_nonneg _ _ hr.le,mul_zero]
  ring

def bias := (stdGaussian E).withDensity (fun x => ENNReal.ofReal (cone N e x))

instance finite_bias : IsFiniteMeasure (bias N e) :=
  isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable (cone_meas N e).aestronglyMeasurable
      (Eventually.of_forall (cone_nn N e))).mpr (cone_int N e))

theorem bias_eval (g : E → ℝ) :
    (∫ x, g x ∂bias N e) = ∫ x, cone N e x * g x ∂stdGaussian E := by
  rw [bias,integral_withDensity_eq_integral_toReal_smul (cone_meas N e).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (cone_nn ..),smul_eq_mul]

theorem bias_mass : (bias N e).real univ = ∫ x, cone N e x ∂stdGaussian E := by
  simpa only [integral_const,smul_eq_mul,mul_one] using bias_eval N e (fun _ => 1)

theorem bias_support : ∀ᵐ x ∂bias N e, (∀ n ∈ N, ⟪x,n⟫ ≤ 0) ∧ 0 < ⟪x,e⟫ := by
  rw [bias,ae_withDensity_iff (cone_meas N e).ennreal_ofReal]
  filter_upwards with x hx
  have h : x ∈ normalConeAtZero N := by
    by_contra h
    simp [cone,h] at hx
  refine ⟨h,?_⟩
  by_contra! hn
  simp [cone,h,max_eq_right hn] at hx

theorem mix (T : Transform) (he : ‖e‖=1) :
    Mixture (bias N e) (dim E) (rescale E) := by
  have hd := dimension e he
  have hb := dim_bounds hd
  refine ⟨by unfold rescale;fun_prop,fun z => by unfold rescale;positivity,?_⟩
  intro t ht
  rw [bias_eval,radial_law T hd (cone_hom N e) ht,bias_mass,kernel_eq ⟨hb.1.le,hb.2⟩ ht,mul_comm]

end BOne.Gauss
