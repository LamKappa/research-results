import BOne.GaussTrio
import BOne.GaussAxis
import BOne.PlanarMetric

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Changing the order of integration for the extra axis and
the residual plane. Both zero and nonzero residuals are allowed. -/
open Planar

theorem alternating_bounds {x y z a b c : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    ‖three x y z a b c‖ ≤ 4 := by
  rw [three,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

theorem expected_bounds (x y z a b c : ℝ) : ‖expected x y z a b c‖ ≤ 4 :=
  alternating_bounds (tail_bounds _) (tail_bounds _) (tail_bounds _)
    (two_bounds ..) (two_bounds ..) (two_bounds ..)

theorem upper_bounds (u v w x y z : ℝ) : ‖upper u v w x y z‖ ≤ 4 := by
  have h (s t a b : ℝ) : hit s a * hit t b ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hit_bounds ..).1 (hit_bounds ..).1,
      (mul_le_of_le_one_left (hit_bounds ..).1 (hit_bounds ..).2).trans (hit_bounds ..).2⟩
  exact alternating_bounds (hit_bounds ..) (hit_bounds ..) (hit_bounds ..) (h ..) (h ..) (h ..)

theorem void_bounds (u v w x y z : ℝ) : ‖void u v w x y z‖ ≤ 4 :=
  (Real.norm_of_nonneg (empty_bound ..).1).trans_le ((empty_bound ..).2.trans
    ((le_abs_self _).trans (upper_bounds ..)))

theorem slide_integral (f : Space → ℝ) (hf : Measurable f) (hh : ∀ v, ‖f v‖ ≤ 4) :
    (∫ t, ∫ z, f (Planar.join t z) ∂stdGaussian Plane ∂γ) = ∫ v, f v ∂stdGaussian Space := by
  have hi : Integrable (fun p : ℝ × Plane => f (toLp 2 p)) (γ.prod (stdGaussian Plane)) :=
    bounded (hf.comp (MeasurableEquiv.toLp 2 _).measurable) (fun _ => hh _)
  rw [integrate,integral_prod _ hi]
  rfl

theorem upper_nested (u v w : Space) (x y z : ℝ) :
    (∫ t, ∫ p, upper ⟪Planar.join t p,u⟫ ⟪Planar.join t p,v⟫ ⟪Planar.join t p,w⟫
      x y z ∂stdGaussian Plane ∂γ) =
      ∫ q, upper ⟪q,u⟫ ⟪q,v⟫ ⟪q,w⟫ x y z ∂stdGaussian Space :=
  slide_integral (fun q => upper ⟪q,u⟫ ⟪q,v⟫ ⟪q,w⟫ x y z) (by unfold upper three;fun_prop) (fun _ => upper_bounds ..)

theorem void_nested (u v w : Space) (x y z : ℝ) :
    (∫ t, ∫ p, void ⟪Planar.join t p,u⟫ ⟪Planar.join t p,v⟫ ⟪Planar.join t p,w⟫
      x y z ∂stdGaussian Plane ∂γ) =
      ∫ q, void ⟪q,u⟫ ⟪q,v⟫ ⟪q,w⟫ x y z ∂stdGaussian Space :=
  slide_integral (fun q => void ⟪q,u⟫ ⟪q,v⟫ ⟪q,w⟫ x y z) (by unfold void;fun_prop) (fun _ => void_bounds ..)

end BOne.Gauss
