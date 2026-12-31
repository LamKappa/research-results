import BOne.CellMeasure
import BOne.GaussSample
import BOne.GaussTrio

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Gauss Planar MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Finset E) (e : E)

def oneHit (i : E) := ∫ g, tail (score i g) ∂bias N e
def twoHit (i j : E) (a : ℝ) := ∫ g, jointProb a (score i g) (score j g) ∂bias N e
def bill (i : E) := ∫ g, bump (score i g) ∂bias N e
def twoMiss (i j : E) (a : ℝ) := mass N e - oneHit N e i - oneHit N e j + twoHit N e i j a
def trial (i j k : E) (a b c : ℝ) := mass N e - oneHit N e i - oneHit N e j - oneHit N e k +
  twoHit N e j k a + twoHit N e k i b + twoHit N e i j c

theorem trial_eq (i j k : E) (a b c : ℝ) :
    trial N e i j k a b c =
      ∫ g, expected (score i g) (score j g) (score k g) a b c ∂bias N e := by
  unfold expected
  rw [three_integral (single_int (score_meas i)) (single_int (score_meas j))
    (single_int (score_meas k)) (double_int measurable_const (score_meas j) (score_meas k))
    (double_int measurable_const (score_meas k) (score_meas i))
    (double_int measurable_const (score_meas i) (score_meas j)),←mass_eval]
  rfl

theorem trial_int (i j k : E) (a b c : ℝ) :
    Integrable (fun g => expected (score i g) (score j g) (score k g) a b c) (bias N e) :=
  three_int (single_int (score_meas i)) (single_int (score_meas j)) (single_int (score_meas k))
    (double_int measurable_const (score_meas j) (score_meas k))
    (double_int measurable_const (score_meas k) (score_meas i))
    (double_int measurable_const (score_meas i) (score_meas j))

theorem twoMiss_eq (i j : E) (a : ℝ) :
    twoMiss N e i j a = ∫ g, two (tail (score i g)) (tail (score j g))
      (jointProb a (score i g) (score j g)) ∂bias N e := by
  unfold twoMiss
  rw [mass_eval,two_integral (single_int (score_meas i)) (single_int (score_meas j))
    (double_int measurable_const (score_meas i) (score_meas j))]
  rfl

theorem bill_bounds (i : E) : 0 ≤ bill N e i ∧ bill N e i ≤ mass N e := by
  rw [bill,mass_eval]
  refine ⟨integral_nonneg (fun _ => (bump_bounds _).1.le),?_⟩
  have h := integral_mono (μ:=bias N e) (bump_int (score_meas i)) (integrable_const 1)
    (fun _ => (bump_bounds _).2)
  simpa using h

theorem twoHit_mono (i j : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    twoHit N e i j a ≤ twoHit N e i j b :=
  integral_mono (double_int measurable_const (score_meas i) (score_meas j))
    (double_int measurable_const (score_meas i) (score_meas j))
    (fun _ => joint_mono hab _ _ ha hb)

theorem twoHit_bound (i j : E) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) π)
    (hb : b ∈ Set.Icc (0:ℝ) π) :
    |twoHit N e i j a - twoHit N e i j b| ≤ mass N e * ((2*π)⁻¹ * |a-b|) := by
  rw [twoHit,twoHit,←integral_sub (double_int measurable_const (score_meas i) (score_meas j))
    (double_int measurable_const (score_meas i) (score_meas j)),←Real.norm_eq_abs,mass_eval]
  rw [mul_comm ((bias N e).real _)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with g
  rw [Real.norm_eq_abs]
  exact angle_bound ha hb _ _

omit [BorelSpace E] in
theorem trial_cycle (i j k : E) (a b c : ℝ) :
    trial N e j k i b c a = trial N e i j k a b c := by unfold trial;ring

end BOne.Cell
