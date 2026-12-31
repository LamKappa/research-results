import BOne.GaussProduct

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Bias by a function homogeneous of degree one adds exactly one
to the dimension in the radial transform. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def radial (w t : ℝ) := if w=0 then Real.exp (-t/2)
  else (1+w*t)^(-(1+w)/(2*w))

def Homogeneous {E : Type} [SMul ℝ E] (f : E → ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ x : E, f (r • x) = r*f x

def Transform : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F],
    0 < Module.finrank ℝ F → ∀ f : F → ℝ, Homogeneous f → ∀ z : ℝ, 0 ≤ z →
      (∫ x, f x * Real.exp (-z*‖x‖^2/2) ∂stdGaussian F) =
        (Real.sqrt (1+z)^((Module.finrank ℝ F)+1))⁻¹ * ∫ x, f x ∂stdGaussian F

def dim (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (Module.finrank ℝ E : ℝ)⁻¹

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dim_bounds (hd : 0 < Module.finrank ℝ E) :
    0 < dim E ∧ dim E ≤ 1 := by
  unfold dim
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hd)⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem dimension (e : E) (he : ‖e‖=1) : 0 < Module.finrank ℝ E := by
  have hx : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  let _ : Nontrivial E := ⟨_,_,hx⟩
  exact Module.finrank_pos

theorem radial_nat {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt (1+(d:ℝ)⁻¹*t)^(d+1))⁻¹ = radial ((d:ℝ)⁻¹) t := by
  rw [radial,ite_eq_right (by positivity),Real.sqrt_eq_rpow,
    ←Real.rpow_natCast,←Real.rpow_mul (by positivity),←Real.rpow_neg (by positivity)]
  congr 1
  push_cast
  field_simp

def rescale (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :=
  Real.sqrt (dim E) * ‖x‖

theorem radial_law (T : Transform) (hd : 0 < Module.finrank ℝ E)
    {f : E → ℝ} (hf : Homogeneous f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, f x * Real.exp (-t*(rescale E x)^2/2) ∂stdGaussian E) =
      radial (dim E) t * ∫ x, f x ∂stdGaussian E := by
  have h := T hd f hf (dim E*t) (by unfold dim;positivity)
  rw [← show (Real.sqrt (1+dim E*t)^(Module.finrank ℝ E+1))⁻¹=radial (dim E) t from radial_nat hd t ht]
  rw [←h]
  apply integral_congr_ae
  filter_upwards with x
  rw [rescale,mul_pow,Real.sq_sqrt (by unfold dim;positivity)]
  ring_nf

end BOne.Gauss
