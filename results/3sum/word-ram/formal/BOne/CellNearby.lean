import BOne.CellLimit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Nearby trials depend only on the limiting weights. Every
fixed nearby trial is admissible at all late samples. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}
variable (D : Series K δ ρ C ε) {v : Profile}
variable {a b c r s t τ : ℝ}

structure Nearby (v : Profile) (ε C a b c : ℝ) : Prop where
  pa : a ∈ Set.Ioo (0:ℝ) π
  pb : b ∈ Set.Ioo (0:ℝ) π
  pc : c ∈ Set.Ioo (0:ℝ) π
  allow : ∃ τ, 0 < τ ∧ τ ≤ share a b c ∧ τ ≤ share b c a ∧ τ ≤ share c a b ∧
    τ ≤ sin a ∧ τ ≤ sin b ∧ τ ≤ sin c ∧
    |share a b c-v.r| < allowance ε C τ ∧ |share b c a-v.s| < allowance ε C τ ∧
    |share c a b-v.t| < allowance ε C τ

theorem Nearby.triangle (q : Nearby v ε C a b c) (he : a+b+c=π) :
    Triangle a b c (share a b c) (share b c a) (share c a b) :=
  (share_trial q.pa q.pb q.pc he).1

theorem Nearby.late (h : Follows D.photos v) (q : Nearby v ε C a b c) (he : a+b+c=π) :
    ∀ᶠ n in lane, ∃ τ, Close (D.p n).r (D.p n).s (D.p n).t a b c
      (share a b c) (share b c a) (share c a b) ε C τ := by
  obtain ⟨τ,ht,h1,h2,h3,t1,t2,t3,e1,e2,e3⟩ := q.allow
  filter_upwards [(h.r.const_sub _).abs.eventually (gt_mem_nhds e1),
    (h.s.const_sub _).abs.eventually (gt_mem_nhds e2),
    (h.t.const_sub _).abs.eventually (gt_mem_nhds e3)] with n hn hm ho
  exact ⟨τ,q.triangle he,(share_trial q.pa q.pb q.pc he).2,(D.valid n).eps,
    (D.valid n).m.hc,ht,h1,h2,h3,t1,t2,t3,le_of_lt hn,le_of_lt hm,le_of_lt ho⟩

theorem tiny_six {x y z u v w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ∃ τ : ℝ, 0 < τ ∧ τ < x ∧ τ < y ∧ τ < z ∧ τ < u ∧ τ < v ∧ τ < w := by
  obtain ⟨τ,hτ,h⟩ := exists_between (lt_min hx (lt_min hy (lt_min hz (lt_min hu (lt_min hv hw)))))
  exact ⟨τ,hτ,by simpa only [lt_min_iff] using h⟩

theorem Interior.nearby {I : Type*} {l : Filter I} {a b c : I → ℝ}
    (q : Interior v δ ρ) (hε : 0 < ε) (hC : 0 < C)
    (ha : Tendsto a l (𝓝 v.a)) (hb : Tendsto b l (𝓝 v.b)) (hc : Tendsto c l (𝓝 v.c)) :
    ∀ᶠ i in l, Nearby v ε C (a i) (b i) (c i) := by
  have hx := sin_pos_of_pos_of_lt_pi q.pa q.lt_pi
  have hy := sin_pos_of_pos_of_lt_pi q.pb (show v.b < π from q.cycle.lt_pi)
  have hz := sin_pos_of_pos_of_lt_pi q.pc (show v.c < π from q.cycle.cycle.lt_pi)
  obtain ⟨τ,ht,h1,h2,h3,t1,t2,t3⟩ := tiny_six q.triangle.hi q.triangle.hj q.triangle.hk hx hy hz
  have hu : 0 < allowance ε C τ := by unfold allowance;positivity
  have hsa := (continuous_sin.tendsto _).comp ha
  have hsb := (continuous_sin.tendsto _).comp hb
  have hsc := (continuous_sin.tendsto _).comp hc
  have hi : Tendsto (fun i => share (a i) (b i) (c i)) l (𝓝 v.r) := by
    rw [←q.first_share]
    exact hsa.div ((hsa.add hsb).add hsc) (by positivity)
  have hj : Tendsto (fun i => share (b i) (c i) (a i)) l (𝓝 v.s) := by
    rw [←show share v.b v.c v.a=v.s from q.cycle.first_share]
    exact hsb.div ((hsb.add hsc).add hsa) (by positivity)
  have hk : Tendsto (fun i => share (c i) (a i) (b i)) l (𝓝 v.t) := by
    rw [←show share v.c v.a v.b=v.t from q.cycle.cycle.first_share]
    exact hsc.div ((hsc.add hsa).add hsb) (by positivity)
  filter_upwards [ha.eventually (Ioo_mem_nhds q.pa q.lt_pi),
    hb.eventually (Ioo_mem_nhds q.pb q.cycle.lt_pi),
    hc.eventually (Ioo_mem_nhds q.pc q.cycle.cycle.lt_pi),
    hi.eventually (lt_mem_nhds h1),hj.eventually (lt_mem_nhds h2),hk.eventually (lt_mem_nhds h3),
    hsa.eventually (lt_mem_nhds t1),hsb.eventually (lt_mem_nhds t2),hsc.eventually (lt_mem_nhds t3),
    hi.eventually (Metric.ball_mem_nhds _ hu),hj.eventually (Metric.ball_mem_nhds _ hu),
    hk.eventually (Metric.ball_mem_nhds _ hu)] with i ai bi ci h1' h2' h3' t1' t2' t3' ui vi wi
  exact ⟨ai,bi,ci,τ,ht,le_of_lt h1',le_of_lt h2',le_of_lt h3',
    le_of_lt t1',le_of_lt t2',le_of_lt t3',ui,vi,wi⟩

end BOne.Cell
