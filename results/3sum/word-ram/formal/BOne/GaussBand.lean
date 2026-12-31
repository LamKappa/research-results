import BOne.GaussSample
import BOne.GaussSphere

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Integrating a score confined to a narrow band. No conditional
distribution or choice of a disintegration is needed. -/
variable {U : Type} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {w : ℝ} {b f g : U → ℝ} {x y r s : ℝ}

def Band (μ : Measure U) (b f : U → ℝ) (x r : ℝ) :=
  ∀ᵐ u ∂μ, |f u - b u*x| ≤ b u*r

theorem band_order {t v x r : ℝ} (h : |v - t*x| ≤ t*r) :
    t*(x-r) ≤ v ∧ v ≤ t*(x+r) := by
  rw [abs_le] at h
  constructor <;> linarith

theorem joint_anti {x x' y y' : ℝ} (a : ℝ) (hx : x ≤ x') (hy : y ≤ y') :
    jointProb a x' y' ≤ jointProb a x y :=
  integral_mono (joint_score _ _ _ _) (joint_score _ _ _ _)
    (fun _ => mul_le_mul (hit_le hx) (hit_le hy) (hit_bounds ..).1 (hit_bounds ..).1)

theorem bump_anti {x y : ℝ} (h : |x| ≤ |y|) : bump y ≤ bump x :=
  exp_le_exp.mpr (by linarith only [sq_le_sq.mpr h])

theorem Band.first (h : Band μ b f x r) (D : Mixture μ w b) (hf : Measurable f) :
    μ.real univ * solo w (x+r) ≤ (∫ u, tail (f u) ∂μ) ∧
    (∫ u, tail (f u) ∂μ) ≤ μ.real univ * solo w (x-r) := by
  rw [←D.single,←D.single]
  constructor
  · apply integral_mono_ae (single_int (D.meas.mul_const _)) (single_int hf)
    filter_upwards [h] with u hu using tail_anti (band_order hu).2
  apply integral_mono_ae (single_int hf) (single_int (D.meas.mul_const _))
  filter_upwards [h] with u hu using tail_anti (band_order hu).1

theorem Band.joint (h : Band μ b f x r) (k : Band μ b g y s) (D : Mixture μ w b)
    (hf : Measurable f) (hg : Measurable g) {a : ℝ} (ha : a ∈ Icc (0:ℝ) π) :
    μ.real univ * jointTail w (x+r) (y+s) a ≤ (∫ u, jointProb a (f u) (g u) ∂μ) ∧
    (∫ u, jointProb a (f u) (g u) ∂μ) ≤ μ.real univ * jointTail w (x-r) (y-s) a := by
  rw [←D.double _ _ ha,←D.double _ _ ha]
  constructor
  · apply integral_mono_ae (double_int measurable_const (D.meas.mul_const _) (D.meas.mul_const _))
      (double_int measurable_const hf hg)
    filter_upwards [h,k] with u hu hv using joint_anti _ (band_order hu).2 (band_order hv).2
  apply integral_mono_ae (double_int measurable_const hf hg)
    (double_int measurable_const (D.meas.mul_const _) (D.meas.mul_const _))
  filter_upwards [h,k] with u hu hv using joint_anti _ (band_order hu).1 (band_order hv).1

theorem Band.bill (h : Band μ b f x r) (D : Mixture μ w b) (hf : Measurable f) :
    μ.real univ * kernel w ((|x|+r)^2) ≤ (∫ u, bump (f u) ∂μ) ∧
    (∫ u, bump (f u) ∂μ) ≤ μ.real univ * kernel w ((max 0 (|x|-r))^2) := by
  rw [←D.bump_eval,←D.bump_eval]
  constructor
  · apply integral_mono_ae (bump_int (D.meas.mul_const _)) (bump_int hf)
    filter_upwards [h] with u hu
    apply bump_anti
    apply le_trans _ (le_abs_self _)
    have ht := (abs_abs_sub_abs_le (f u) (b u*x)).trans hu
    rw [abs_mul,abs_of_nonneg (D.nn u),abs_le] at ht
    linarith
  apply integral_mono_ae (bump_int hf) (bump_int (D.meas.mul_const _))
  filter_upwards [h] with u hu
  apply bump_anti
  have ht := (abs_abs_sub_abs_le (f u) (b u*x)).trans hu
  rw [abs_mul,abs_of_nonneg (D.nn u),abs_le] at ht
  rw [abs_mul,abs_of_nonneg (D.nn u),abs_of_nonneg (le_max_left ..),
    mul_max_of_nonneg _ _ (D.nn u),mul_zero,max_le_iff]
  exact ⟨abs_nonneg _,by linarith⟩

end BOne.Gauss
