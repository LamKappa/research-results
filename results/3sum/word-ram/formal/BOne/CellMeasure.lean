import BOne.GaussBias
import BOne.CellThree

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! A horizontal cell carries the same Gaussian bias in every
vertical section. -/
open Gauss Planar MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Finset E) (e : E)

def keep (S : Finset (Planar.Product E)) (x : E) (z : Plane) :=
  (normalConeAtZero S).indicator (fun _ => (1:ℝ)) (Planar.join x z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem test_bare (x : E) (z : Plane) :
    Planar.join x z ∈ normalConeAtZero (bare N) ↔ x ∈ normalConeAtZero N := by
  simp [normalConeAtZero,bare,Planar.join,WithLp.prod_inner_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem decompose (S : Finset (Planar.Product E)) (x : E) (z : Plane) :
    cone (bare N ∪ S) (Planar.join e 0) (Planar.join x z) =
      cone N e x * keep S x z := by
  have h : Planar.join x z ∈ normalConeAtZero (bare N ∪ S) ↔
      x ∈ normalConeAtZero N ∧ Planar.join x z ∈ normalConeAtZero S := by
    rw [←test_bare N x z]
    simp only [normalConeAtZero,Set.mem_ofPred_eq,Finset.forall_mem_union]
  have he : ⟪Planar.join x z,Planar.join e 0⟫ = ⟪x,e⟫ := by
    simp [Planar.join,WithLp.prod_inner_apply]
  simp only [cone,keep,Set.indicator,h,he]
  split_ifs <;> simp <;> tauto

omit [FiniteDimensional ℝ E] in
theorem keep_meas (S : Finset (Planar.Product E)) : Measurable (Function.uncurry (keep S)) :=
  (measurable_const.indicator (measurableSet_normalConeAtZero S)).comp
    (MeasurableEquiv.toLp 2 (E × Plane)).measurable

theorem flat_eval (S : Finset (Planar.Product E)) :
    flatProbe N e S = ∫ x, ∫ z, keep S x z ∂stdGaussian Plane ∂bias N e := by
  have hk : ∀ p : E × Plane, ‖Function.uncurry (keep S) p‖ ≤ 1 := by
    intro p
    simp only [Function.uncurry,keep,Set.indicator]
    split <;> simp
  have hi := ((cone_int N e).comp_fst (stdGaussian Plane)).mul_bdd
    (keep_meas S).aestronglyMeasurable (Eventually.of_forall hk)
  have he : flatProbe N e S =
      ∫ u, cone (bare N ∪ S) (Planar.join e 0) u ∂stdGaussian _ := by
    rw [flatProbe,Width.shade,←integral_const_mul,←integral_indicator
      (measurableSet_normalConeAtZero _)]
    rfl
  rw [he,integrate,bias_eval]
  refine Eq.trans ?_ ((integral_prod _ hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with p using decompose N e S p.1 p.2
  · simp only [Function.uncurry,integral_const_mul]

theorem mass_eval : mass N e = (bias N e).real Set.univ := by
  rw [mass,flat_eval]
  have h (x : E) (z : Plane) : keep ∅ x z = 1 := by simp [keep,normalConeAtZero]
  simp [h]

end BOne.Cell
