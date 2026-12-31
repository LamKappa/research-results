import BOne.GainSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! Pass only bounded one-dimensional slopes through the integral.
Both endpoint slopes may vanish. -/
open MeasureTheory
variable {F : ℝ → ℝ → ℝ} (hf : Segment F)
def psi (F : ℝ → ℝ → ℝ) (v : ℝ) := slopeR (F v) 1
def realized (F : ℝ → ℝ → ℝ) :=
  ∀ h, 0 < h → 0 < g (F 0) h → ∃ D, Motion F h D

include hf
theorem mean_limit : Tendsto (fun h => M F h / h) (𝓝[>] 0)
    (𝓝 (∫ v in (0:ℝ)..1, psi F v)) := by
  have lim : Tendsto (fun h => ∫ v in (0:ℝ)..1, k (F v) h / h) (𝓝[>] 0)
      (𝓝 (∫ v in (0:ℝ)..1, psi F v)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      refine ((k_cont hf hh).div_const h |>.mono ?_).aestronglyMeasurable measurableSet_uIoc
      rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
      exact Ioc_subset_Icc_self
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with h hh hu
      refine Eventually.of_forall fun v hv => ?_
      rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hv
      obtain ⟨lo,hi⟩ := (hf.1 v (Ioc_subset_Icc_self hv)).next_bounds hh
      rw [Real.norm_of_nonneg lo]
      exact hi.trans (by linarith only [show h < 1 from hu])
    · exact intervalIntegrable_const
    refine Eventually.of_forall fun v hv => ?_
    rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hv
    exact (hf.1 v (Ioc_subset_Icc_self hv)).limit_next
  simpa only [M,intervalIntegral.integral_div] using lim

theorem normalized {h : ℝ} (hh : 0 < h) (q : realized F) :
    sec (F 0) 1 h * sec (F 1) 1 h ≤ (M F h / h)^2 := by
  rcases (Leg.incr (hf.1 0 ⟨le_rfl,zero_le_one⟩) hh).eq_or_lt with hz|hp
  · unfold sec
    rw [←hz,zero_div,zero_mul]
    exact sq_nonneg _
  obtain ⟨_,m⟩ := q h hh hp
  rw [sec,sec,div_mul_div_comm,div_pow,sq h]
  exact div_le_div_of_nonneg_right (finite_mean hf hh hp m) (by positivity)

theorem slope_mean (q : realized F) :
    psi F 0*psi F 1 ≤ (∫ v in (0:ℝ)..1, psi F v)^2 := by
  have h0 := (hf.1 0 ⟨le_rfl,zero_le_one⟩).limit zero_le_one
  have h1 := (hf.1 1 ⟨zero_le_one,le_rfl⟩).limit zero_le_one
  refine le_of_tendsto_of_tendsto (h0.mul h1) ((mean_limit hf).pow 2) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using normalized hf hh q

end BOne.Gain
