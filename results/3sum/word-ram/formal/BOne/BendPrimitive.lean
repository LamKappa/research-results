import BOne.BendRegular

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Uniform integration in fixed and moving intervals. Continuity
is proved in the Euclidean parameter space before passing to filters. -/
variable {d p q k t T U a b x y ε : ℝ}
variable {F : Fn} {v : Quad}
open scoped Interval
def Span (a : ℝ) := a ∈ Icc (0:ℝ) 1
theorem root : Span 0 := ⟨le_rfl,zero_le_one⟩

def area (F : Fn) (v : Quad) (a : ℝ) := ∫ t in (0:ℝ)..a, slice F v t
def both (F : Fn) (v : Quad) (T U : ℝ) := 2 * area F v T - area F v U

theorem segment_inside (ha : Span a) (hb : Span b) (ht : t ∈ Ι a b) : t ∈ Ioc (0:ℝ) 1 := by
  rcases mem_uIoc.mp ht with h|h
  · exact ⟨ha.1.trans_lt h.1,h.2.trans hb.2⟩
  exact ⟨hb.1.trans_lt h.1,h.2.trans ha.2⟩

theorem bound_cont (hv : well v) : ContinuousAt bound v := by
  have hp : 0 < v.2.1 := hv
  unfold bound ceiling
  fun_prop (disch:=positivity)

theorem nearby (hv : well v) : ∀ᶠ u in 𝓝 v, well u ∧ bound u ≤ bound v+1 := by
  have hp : Continuous (fun u : Quad => u.2.1) := by fun_prop
  have h : 0 < v.2.1 := hv
  filter_upwards [hp.continuousAt.eventually (lt_mem_nhds h),
    (bound_cont hv).eventually (gt_mem_nhds (lt_add_one (bound v)))] with u hu h' using ⟨hu,h'.le⟩

variable (g : Regular F) (hv : well v)
include g hv

theorem Regular.int (ha : Span a) (hb : Span b) : IntervalIntegrable (slice F v) volume a b := by
  apply IntervalIntegrable.mono_fun' (intervalIntegrable_const :
    IntervalIntegrable (fun _ => bound v) volume a b) (g.meas _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht using
    g.est hv _ (segment_inside ha hb ht)

theorem Regular.lip (ha : Span a) (hb : Span b) :
    |area F v b - area F v a| ≤ bound v*|b-a| := by
  rw [area,area,←intervalIntegral.integral_add_adjacent_intervals (g.int hv root ha)
    (g.int hv ha hb),add_sub_cancel_left,←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (Eventually.of_forall fun t ht => g.est hv _ (segment_inside ha hb ht))

theorem Regular.cont (ha : Span a) : ContinuousAt (fun v => area F v a) v := by
  apply intervalIntegral.continuousAt_of_dominated_interval
    (F:=slice F) (bound:=fun _ => bound v+1)
  · exact Eventually.of_forall fun _ => (g.meas _).aestronglyMeasurable
  · filter_upwards [nearby hv] with u hu
    exact Eventually.of_forall fun t ht => (g.est hu.1 _ (segment_inside root ha ht)).trans hu.2
  · exact intervalIntegrable_const
  exact Eventually.of_forall fun t ht => g.fixed hv t (segment_inside root ha ht).1

theorem Regular.tend {I : Type*} {l : Filter I} {w : I → Quad} {x : I → ℝ}
    (hw : Tendsto w l (𝓝 v)) (hx : Tendsto x l (𝓝 a)) (ha : Span a) (hs : ∀ᶠ i in l, Span (x i)) :
    Tendsto (fun i => area F (w i) (x i)) l (𝓝 (area F v a)) := by
  have h1 := (g.cont hv ha).tendsto.comp hw
  have h2 := ((bound_cont hv).tendsto.comp hw).mul (hx.sub_const a).abs
  rw [sub_self,abs_zero,mul_zero] at h2
  have h3 := h1.sub h2
  have h4 := h1.add h2
  rw [sub_zero] at h3
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h4 ?_ ?_
  all_goals
    filter_upwards [hw.eventually (nearby hv),hs] with i hi hj
    have h := abs_le.mp (g.lip hi.1 ha hj)
    simp only [Function.comp_apply]
    linarith only [h.1,h.2]

theorem Regular.both_tend {I : Type*} {l : Filter I} {w : I → Quad} {x y : I → ℝ}
    (hw : Tendsto w l (𝓝 v)) (hx : Tendsto x l (𝓝 T)) (hy : Tendsto y l (𝓝 U))
    (ht : Span T) (hu : Span U) (hs : ∀ᶠ i in l, Span (x i) ∧ Span (y i)) :
    Tendsto (fun i => both F (w i) (x i) (y i)) l (𝓝 (both F v T U)) :=
  ((g.tend hv hw hx ht (hs.mono fun _ h => h.1)).const_mul 2).sub
    (g.tend hv hw hy hu (hs.mono fun _ h => h.2))

end BOne.Bend
