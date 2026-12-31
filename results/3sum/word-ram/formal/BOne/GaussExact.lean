import BOne.GaussDilation
import OAI.Probability.Perceptron.Sphere.GaussianPolar

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Explicit change of scale under the fixed Gaussian. Only the
positive-dimensional density representation from the pinned upstream
source is required. -/
open OAI.SphericalPerceptronFreeEnergy
theorem as_integral (n : ℕ) (g : RadialSpace n → ℝ) :
    (∫ x, g x ∂stdGaussian _) =
      ∫ x, canonicalRadialDensity n 1 x * g x := by
  rw [←canonicalRadialMass_eq_stdGaussian n,canonicalRadialMass,
    integral_withDensity_eq_integral_toReal_smul
      (canonicalRadialDensity_continuous n 1).measurable.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (canonicalRadialDensity_pos _ _ _).le]

theorem raw_change (n : ℕ) (g : RadialSpace n → ℝ) (hg : Homogeneous g)
    (z : ℝ) (hz : 0 ≤ z) :
    (∫ x, g x * Real.exp (-z*‖x‖^2/2) ∂stdGaussian _) =
      (Real.sqrt (1+z)^((n+1)+1))⁻¹ * ∫ x, g x ∂stdGaussian _ := by
  let r := Real.sqrt (1+z)
  have hr : 0 < r := by unfold r;positivity
  have hr' : r^2=1+z := Real.sq_sqrt (by positivity)
  let G := fun x => canonicalRadialDensity n 1 x * g x
  have he (x) :
      canonicalRadialDensity n 1 x * (g x * Real.exp (-z*‖x‖^2/2)) = r⁻¹ * G (r • x) := by
    unfold G canonicalRadialDensity
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,hr',hg r hr]
    rw [show -(1/2:ℝ)*((1+z)*‖x‖^2) = -(1/2:ℝ)*‖x‖^2+ -z*‖x‖^2/2 by ring,
      Real.exp_add]
    field_simp
  rw [as_integral n,as_integral n g]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg _ G r (hR:=hr.le),
    smul_eq_mul,finrank_euclideanSpace,Fintype.card_fin,pow_succ _ (n+1),mul_inv_rev,mul_assoc]

theorem transform : Transform := by
  intro E _ _ _ _ _ hd f hf z hz
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let e : RadialSpace n ≃ₗᵢ[ℝ] E := by
    change EuclideanSpace ℝ (Fin n.succ) ≃ₗᵢ[ℝ] E
    rw [←hn]
    exact (stdOrthonormalBasis ℝ E).repr.symm
  have hm : MeasurePreserving e (stdGaussian _) (stdGaussian E) :=
    ⟨e.continuous.measurable,stdGaussian_map e⟩
  have he := hm.integral_comp e.toHomeomorph.measurableEmbedding (fun x => f x*Real.exp (-z*‖x‖^2/2))
  have hh := hm.integral_comp e.toHomeomorph.measurableEmbedding f
  rw [←he,←hh,hn]
  simp only [LinearIsometryEquiv.norm_map]
  exact raw_change n (f ∘ e) (fun r hr x => by
    simp only [Function.comp_apply,map_smul,hf r hr]) z hz

end BOne.Gauss
