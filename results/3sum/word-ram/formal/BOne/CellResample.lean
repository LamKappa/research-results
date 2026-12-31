import BOne.CellVoid
import BOne.GaussUndo

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Explicit transport of the alternating sum on normalization.
The three residuals may instead be tested without normalization via
the missed event itself, which handles a zero radius. -/
open Gauss Planar MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Finset E) (e : E)
variable {u v w : Plane} {l m n a b c a' b' c' r s z : ℝ}
  (i j k : E) (d : Diagram (Planar.join l u) (Planar.join m v) (Planar.join n w) a b c)

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem augmented_pair (g : E) (t l : ℝ) :
    score (Gauss.extend i l) (Gauss.extend g t) = score i g-t*l := by
  rw [score,score,extend_dot];ring

include d in
theorem trial_unwind (d' : Diagram (r⁻¹ • u) (s⁻¹ • v) (z⁻¹ • w) a' b' c')
    (hr : 0 < r) (hs : 0 < s) (hz : 0 < z) :
    trial (wall N) (ground e) (r⁻¹ • Gauss.extend i l) (s⁻¹ • Gauss.extend j m)
      (z⁻¹ • Gauss.extend k n) a' b' c' = trial N e i j k a b c := by
  let f := fun x => expected (score (r⁻¹ • Gauss.extend i l) x)
    (score (s⁻¹ • Gauss.extend j m) x) (score (z⁻¹ • Gauss.extend k n) x) a' b' c'
  have hm : Measurable f := by unfold f expected three;fun_prop
  rw [trial_eq,trial_eq]
  change (∫ x, f x ∂bias (wall N) (ground e)) = _
  rw [augmented N e f hm (fun x => expected_bounds ..)]
  exact integral_congr_ae (Eventually.of_forall fun g => compare_expected i j k g d d' hr hs hz)

def innerVoid (g : Aug E) (i j k : Aug E) (u v w : Plane) :=
  ∫ p, Gauss.void ⟪p,u⟫ ⟪p,v⟫ ⟪p,w⟫ (score i g) (score j g) (score k g) ∂stdGaussian Plane

omit [FiniteDimensional ℝ E] in
theorem inner_meas (i j k : Aug E) (u v w : Plane) :
    Measurable (fun g => innerVoid g i j k u v w) := by
  unfold innerVoid
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry Gauss.void
  fun_prop

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem inner_bound (g : Aug E) (i j k : Aug E) (u v w : Plane) :
    ‖innerVoid g i j k u v w‖ ≤ 4 := by
  unfold innerVoid
  refine (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun _ => void_bounds ..)).trans ?_
  simp

include d in
theorem flat_unwind :
    flatThree (wall N) (ground e) u v w (Gauss.extend i l) (Gauss.extend j m)
      (Gauss.extend k n) ≤ trial N e i j k a b c := by
  let f := fun g => innerVoid g (Gauss.extend i l) (Gauss.extend j m) (Gauss.extend k n) u v w
  rw [flatThree,flat_eval,trial_eq]
  simp only [triple_keep]
  change (∫ g, f g ∂bias (wall N) (ground e)) ≤ _
  rw [augmented N e f (inner_meas ..) (fun _ => inner_bound ..)]
  apply integral_mono_of_nonneg _ (trial_int ..)
  · filter_upwards with g
    change (∫ t, f (Gauss.extend g t) ∂γ) ≤ _
    unfold f innerVoid Gauss.void
    simp only [hit_axis]
    have h := d.bound (score i g) (score j g) (score k g)
    rw [←void_nested] at h
    exact h
  exact Eventually.of_forall fun _ => integral_nonneg fun _ => integral_nonneg fun _ =>
    (empty_bound ..).1

end BOne.Cell
