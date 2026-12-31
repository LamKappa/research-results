import BOne.GainLimit
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! Interpolation with an affine inverse square root. Only interior
strict inequalities are needed in the integral comparison. -/
open MeasureTheory

def mix (a b t : ℝ) := (1-t)*a+t*b
def test (a b t : ℝ) := 1/(mix a b t)^2

variable {a b t : ℝ}
theorem mix_range (h : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) : mix a b t ∈ Icc a b := by
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h ht.1]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)]

theorem mix_strict (h : a < b) (ht : t ∈ Ioo (0:ℝ) 1) : mix a b t ∈ Ioo a b := by
  unfold mix
  constructor
  · linarith only [mul_lt_mul_of_pos_left h ht.1]
  linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr ht.2)]

theorem mix_pos (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) : 0 < mix a b t := by
  rcases ht.1.eq_or_lt with ht'|ht'
  · simpa [←ht',mix] using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le)
    (mul_pos ht' hb)

theorem test_cont (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (test a b) (Icc 0 1) :=
  continuousOn_const.div ((show Continuous (mix a b) by unfold mix;fun_prop).continuousOn.pow 2)
    (fun _ ht => (pow_pos (mix_pos ha hb ht) _).ne')

theorem test_mean (ha : 0 < a) (hb : 0 < b) :
    (∫ v in (0:ℝ)..1, test a b v) = 1/(a*b) := by
  let G (x) := x / (a*mix a b x)
  have hd (x) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt G (test a b x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hq : HasDerivAt (mix a b) ((-1)*a+1*b) x :=
      (((hasDerivAt_id' x).const_sub 1).mul_const a).add ((hasDerivAt_id' x).mul_const b)
    have h0 := mix_pos ha hb hx
    have h := (hasDerivAt_id' x).div (hq.const_mul a) (mul_pos ha h0).ne'
    convert! h using 1
    rw [test]
    field_simp
    unfold mix
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((test_cont ha hb).intervalIntegrable_of_Icc zero_le_one)]
  simp [G,mix]

theorem exclude {F : ℝ → ℝ → ℝ} (hf : Segment F) (q : realized F)
    (ha : 0 < a) (hb : 0 < b) (h0 : 1/a^2 ≤ psi F 0) (h1 : 1/b^2 ≤ psi F 1)
    (lt : ∀ t ∈ Ioo (0:ℝ) 1, psi F t < test a b t) : False := by
  have hn : 0 ≤ ∫ t in (0:ℝ)..1, psi F t := intervalIntegral.integral_nonneg zero_le_one
    fun x hx => ((hf.1 x hx).slope_bounds zero_le_one).1
  have hq : (1/(a*b))^2 ≤ psi F 0*psi F 1 := by
    rw [div_pow,one_pow,mul_pow,←one_div_mul_one_div]
    exact mul_le_mul h0 h1 (by positivity) ((by positivity : 0 ≤ 1/a^2).trans h0)
  have he := (sq_le_sq₀ (by positivity) hn).mp (hq.trans (slope_mean hf q))
  by_cases hi : IntervalIntegrable (psi F) volume 0 1
  · have hc := (test_cont ha hb).intervalIntegrable_of_Icc zero_le_one (μ:=volume)
    have hl := intervalIntegral.intervalIntegral_pos_of_pos_on (hc.sub hi)
      (fun x hx => sub_pos.mpr (lt x hx)) zero_lt_one
    rw [intervalIntegral.integral_sub hc hi,test_mean ha hb] at hl
    exact hl.not_ge (sub_nonpos.mpr he)
  rw [intervalIntegral.integral_undef hi] at he
  exact (by positivity : 0 < 1/(a*b)).not_ge he

end BOne.Gain
