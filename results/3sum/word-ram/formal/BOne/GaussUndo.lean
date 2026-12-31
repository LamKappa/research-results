import BOne.GaussSquare
import BOne.GaussNested

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! On undoing the normalization by the residual lengths, the
three comparisons are unchanged pointwise, including ties. -/
open Planar
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hit_axis (i g : E) (t l : ℝ) (v p : Plane) :
    hit ⟪p,v⟫ (score (extend i l) (extend g t)) =
      hit ⟪Planar.join t p,Planar.join l v⟫ (score i g) := by
  rw [score,score,extend_dot,pair_point]
  unfold hit
  simp only [show (-(⟪g,i⟫+t*l) < ⟪p,v⟫) ↔ (-⟪g,i⟫ < t*l+⟪p,v⟫) by constructor <;>intro h <;>linarith]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hit_unscaled (i g : E) (t l : ℝ) (v p : Plane) {r : ℝ} (hr : 0 < r) :
    hit ⟪p,r⁻¹ • v⟫ (score (r⁻¹ • extend i l) (extend g t)) =
      hit ⟪Planar.join t p,Planar.join l v⟫ (score i g) := by
  rw [←hit_axis,real_inner_smul_right,score,real_inner_smul_right,score,←mul_neg]
  unfold hit
  simp only [mul_lt_mul_iff_right₀ (inv_pos.mpr hr)]

variable {u v w : Plane} {l m n a b c a' b' c' r s z : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compare_expected (i j k g : E)
    (d : Diagram (Planar.join l u) (Planar.join m v) (Planar.join n w) a b c)
    (d' : Diagram (r⁻¹ • u) (s⁻¹ • v) (z⁻¹ • w) a' b' c')
    (hr : 0 < r) (hs : 0 < s) (hz : 0 < z) :
    (∫ t, expected (score (r⁻¹ • extend i l) (extend g t))
      (score (s⁻¹ • extend j m) (extend g t)) (score (z⁻¹ • extend k n) (extend g t))
      a' b' c' ∂γ) = expected (score i g) (score j g) (score k g) a b c := by
  rw [←d.eval,←upper_nested]
  apply integral_congr_ae
  filter_upwards with t
  rw [←d'.eval]
  apply integral_congr_ae
  filter_upwards with p
  unfold upper
  rw [hit_unscaled _ _ _ _ _ _ hr,hit_unscaled _ _ _ _ _ _ hs,hit_unscaled _ _ _ _ _ _ hz]

end BOne.Gauss
