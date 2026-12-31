import BOne.GaussProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! One-dimensional tail, always with strict upper test. -/
abbrev γ := stdGaussian ℝ
def hit (x a : ℝ) := if a < x then (1:ℝ) else 0
def pdf (x : ℝ) := gaussianPDFReal 0 1 x
def tail (a : ℝ) := ∫ x, hit x a ∂γ

theorem hit_bounds (x a : ℝ) : hit x a ∈ Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

@[fun_prop] theorem hit_meas {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => hit (f x) (g x)) :=
  Measurable.ite (measurableSet_lt hg hf) measurable_const measurable_const

theorem bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {c : ℝ} (hb : ∀ x, ‖f x‖ ≤ c) :
    Integrable f μ :=
  (integrable_const c).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

theorem prob {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg (fun x => (hb x).1), by
    apply (le_trans (le_abs_self _))
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ:=μ) (f:=f) (C:=(1:ℝ)) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hb x).1];exact (hb x).2)⟩

theorem tail_bounds (a : ℝ) : tail a ∈ Icc (0:ℝ) 1 := prob (fun x => hit_bounds x a)

theorem pdf_eq (x : ℝ) :
    pdf x = (√(2*π))⁻¹ * Real.exp (-(x^2)/2) := by simp [pdf,gaussianPDFReal]

theorem pdf_pos (x : ℝ) : 0 < pdf x := gaussianPDFReal_pos _ _ _ (by norm_num)
theorem pdf_upper (x : ℝ) : pdf x ≤ (√(2*π))⁻¹ := by
  rw [pdf_eq]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))

theorem pdf_cont : Continuous pdf := by simp_rw [show pdf = _ from funext pdf_eq];fun_prop

theorem tail_pdf (a : ℝ) : tail a = ∫ x in Ioi a, pdf x := by
  rw [tail,show γ = _ from real,integral_gaussianReal_eq_integral_smul (by norm_num)]
  rw [←integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [hit,pdf,indicator, mul_ite])

theorem tail_diff (a b : ℝ) : tail a-tail b=∫ x in a..b,pdf x := by
  have hi : Integrable pdf := integrable_gaussianPDFReal _ _
  rw [tail_pdf,tail_pdf]
  exact intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn

theorem tail_deriv (a : ℝ) : HasDerivAt tail (-pdf a) a := by
  have h := intervalIntegral.integral_hasDerivAt_right (a:=a) (b:=a)
    (pdf_cont.intervalIntegrable a a)
    pdf_cont.stronglyMeasurable.stronglyMeasurableAtFilter pdf_cont.continuousAt
  apply (h.const_sub (tail a)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun x => by simp only [←tail_diff,sub_sub_cancel])

theorem tail_cont : Continuous tail := continuous_iff_continuousAt.mpr
  (fun a => (tail_deriv a).continuousAt)

theorem pdf_deriv (a : ℝ) : HasDerivAt pdf (-a * pdf a) a := by
  have h := ((((hasDerivAt_id' a).pow 2).neg).div_const 2).exp.const_mul (√(2*π))⁻¹
  rw [show pdf = _ from funext pdf_eq]
  convert! h using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

end BOne.Gauss
