import BOne.GainArea

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! Endpoint geometric mean, still at positive increment size. -/
variable {F D : ℝ → ℝ → ℝ} {h b : ℝ}

theorem bound_near (hf : Segment F) (hh : 0 < h) (hb : b < g (F 1) h) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ v ∈ Icc (start d) 1, b ≤ g (F v) h := by
  obtain ⟨δ,hδ,hw⟩ := Metric.continuousWithinAt_iff.mp
    (g_cont hf hh 1 (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩))
      _ (sub_pos.mpr hb)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with d hd hD v hv
  have hd : 0 < d := hd
  have hD : d < δ := hD
  have hlo : 1-d ≤ start d := by
    rw [start,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg d]
  have q := hw ⟨(splits hd).1.le.trans hv.1,hv.2⟩
    (show dist v 1 < δ by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2)]
      linarith only [hD,hlo,hv.1])
  rw [Real.dist_eq] at q
  linarith only [(abs_lt.mp q).1]

theorem finite_mean (hf : Segment F) (hh : 0 < h) (h0 : 0 < g (F 0) h)
    (m : Motion F h D) : g (F 0) h * g (F 1) h ≤ (M F h)^2 := by
  by_contra! bad
  obtain ⟨b,hl,hb⟩ := exists_between ((div_lt_iff₀' h0).mpr bad)
  have hp := (div_nonneg (sq_nonneg _) h0.le).trans hl.le
  have tr : Tendsto (fun d => (M F h)^2*((1+d)*(2+d))) (𝓝[>] (0:ℝ))
      (𝓝 ((M F h)^2*((1+0)*(2+0)))) :=
    (show Continuous (fun d => (M F h)^2*((1+d)*(2+d))) by fun_prop).continuousWithinAt
  have hh' : 2*g (F 0) h*b ≤ (M F h)^2*((1+0)*(2+0)) := by
    apply ge_of_tendsto tr
    filter_upwards [self_mem_nhdsWithin,bound_near hf hh hb] with d hd he using
      two_sided hf hh m hd hp h0 he
  linarith only [hh',(div_lt_iff₀' h0).mp hl]

end BOne.Gain
