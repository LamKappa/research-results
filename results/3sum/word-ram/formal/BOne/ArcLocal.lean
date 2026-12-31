import BOne.ArcBalance
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Arc
open Filter Set Real Gauss

/-! Local existence of a nearby solution requires no choice of
a differentiable branch. A negative partial derivative suffices. -/
variable {d x y z a b c t R : ℝ}

theorem bracket {f : ℝ → ℝ} {u B : ℝ} (h : HasDerivAt f d t)
    (hd : d < 0) (hB : 0 < B) (e : f t=u) :
    ∃ l r, t-B ≤ l ∧ l ≤ r ∧ r ≤ t+B ∧ f r < u ∧ u < f l := by
  have hl := (h.tendsto_slope_zero_left.eventually (gt_mem_nhds hd)).and
    (Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (neg_lt_zero.mpr hB))))
  have hr := (h.tendsto_slope_zero_right.eventually (gt_mem_nhds hd)).and
    (Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hB)))
  obtain ⟨l,hl,h1,h2⟩ := hl.exists
  obtain ⟨r,hr,h3,h4⟩ := hr.exists
  change l < 0 at h1
  change -B < l at h2
  change 0 < r at h3
  change r < B at h4
  refine ⟨t+l,t+r,by linarith,by linarith,by linarith,?_,?_⟩
  · have hh : r⁻¹ * (f (t+r)-f t)<0 := hr
    rw [e] at hh
    exact sub_neg.mp (neg_of_mul_neg_right hh (by positivity))
  have hh : l⁻¹ * (f (t+l)-f t)<0 := hl
  rw [e] at hh
  by_contra! h'
  exact hh.not_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr h1.le) (sub_nonpos.mpr h'))

theorem nearby_root {U : Type*} [PseudoMetricSpace U] (F : ℝ × U → ℝ)
    (h : Continuous F) {u : U} {Q : ℝ × U → Prop}
    (he : F (t,u)=x) (hf : HasDerivAt (fun r => F (r,u)) d t)
    (hd : d < 0) (hq : ∀ᶠ v in 𝓝 (t,u), Q v) :
    ∀ᶠ y in 𝓝 u, ∃ r, F (r,y)=x ∧ Q (r,y) := by
  obtain ⟨B,hB,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hq
  obtain ⟨l,r,hl,hlr,hr,hu,hu'⟩ := bracket hf hd hB he
  have hc (z : ℝ) : Continuous (fun y => F (z,y)) := h.comp (continuous_const.prodMk continuous_id')
  filter_upwards [Metric.closedBall_mem_nhds u hB,(hc r).continuousAt.eventually (gt_mem_nhds hu),
    (hc l).continuousAt.eventually (lt_mem_nhds hu')] with y hy h1 h2
  have hv : ContinuousOn (fun z => F (z,y)) (Icc l r) :=
    (h.comp (continuous_id'.prodMk continuous_const)).continuousOn
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hlr hv
    (show x ∈ Icc (F (r,y)) (F (l,y)) from ⟨h1.le,h2.le⟩)
  refine ⟨z,hz',hs ?_⟩
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨by rw [Real.dist_eq,abs_le];constructor <;> linarith only [hz.1,hz.2,hl,hr],hy⟩

theorem velocity_formula (hr : 0 < R) (hx : x=R*cos a) (ha : a ∈ Ioo (0:ℝ) π) :
    velocity x R⁻¹ = -R*cos a/sin a := by
  have hs := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  rw [velocity,hx,inv_mul_cancel_left₀ hr.ne',←sin_sq,sqrt_sq hs.le]
  ring

theorem velocity_pair (hr : 0 < R) (hx : x=R*cos a) (hy : y=R*cos b)
    (ha : a ∈ Ioo (0:ℝ) π) (hb : b ∈ Ioo (0:ℝ) π) (h : a+b < π) :
    velocity x R⁻¹ + velocity y R⁻¹ < 0 := by
  have ha' := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hb' := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hs := sin_pos_of_pos_of_lt_pi (add_pos ha.1 hb.1) h
  rw [sin_add] at hs
  rw [velocity_formula hr hx ha,velocity_formula hr hy hb]
  field_simp
  nlinarith only [mul_pos hr hs]

end BOne.Arc
