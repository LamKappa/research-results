import BOne.CellNearby

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! The cone and its atlas have now disappeared. Only a finite
list of real numbers and a local two-sided obstruction remain. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}
variable (D : Series K δ ρ C ε) {v : Profile}

def Profile.bid (v : Profile) (ε u w a b c : ℝ) :=
  v.test u w a b c (share a b c) (share b c a) (share c a b) ε

def Corners (v : Profile) (ε C : ℝ) :=
  ∀ u w a b c a' b' c', Nearby v ε C a b c → a+b+c=π →
    Nearby v ε C a' b' c' → a'+b'+c'=π → |u| ≤ 1 → |w| ≤ 1 →
    min (v.bid ε u w a b c) (v.bid ε (-u) (-w) a' b' c') ≤ v.center ε

structure Contact (v : Profile) (δ ρ C ε : ℝ) : Prop extends Interior v δ ρ where
  he : 0 < ε
  hc : 0 < C
  xTest : Corners v ε C
  yTest : Corners v.cycle ε C
  zTest : Corners v.cycle.cycle ε C

theorem Contact.cycle (q : Contact v δ ρ C ε) : Contact v.cycle δ ρ C ε :=
  ⟨q.toInterior.cycle,q.he,q.hc,q.yTest,q.zTest,q.xTest⟩

theorem Series.corners [Infinite K] (pr : Geom.AdmitsPrices K)
    (h : Follows D.photos v) (hv : Interior v δ ρ) : Corners v ε C := by
  intro u w a b c a' b' c' ha he hb he' hu hw
  have L1 := D.fixed h u w (ha.triangle he)
  have L2 := D.fixed h (-u) (-w) (hb.triangle he')
  have L3 := ((D.center h hv).sub D.tend).add_const (peak K ε)
  rw [sub_add_cancel] at L3
  apply le_of_tendsto_of_tendsto (L1.min L2) L3
  filter_upwards [ha.late D h he,hb.late D h he'] with n hn hn'
  obtain ⟨τ,h1⟩ := hn
  obtain ⟨τ',h2⟩ := hn'
  exact (D.valid n).corner pr h1 h2 hu hw

include D in
theorem Series.contact [Infinite K] (pr : Geom.AdmitsPrices K) :
    ∃ v, Contact v δ ρ C ε := by
  obtain ⟨v,hv,h⟩ := choose_profile (p:=D.photos) (fun n => (D.valid n).valid)
  have h1 := D.interior hv h
  exact ⟨v,h1,(D.valid 0).eps,(D.valid 0).m.hc,D.corners pr h h1,
    D.cycle.corners pr h.cycle h1.cycle,D.cycle.cycle.corners pr h.cycle.cycle h1.cycle.cycle⟩

theorem Contact.amax (q : Contact v δ ρ C ε)
    {a b c : ℝ} (h : Nearby v ε C a b c) (he : a+b+c=π) :
    v.bid ε 0 0 a b c ≤ v.center ε := by
  simpa only [neg_zero,min_self] using q.xTest 0 0 a b c a b c h he h he
    (by norm_num) (by norm_num)

theorem Interior.same (q : Interior v δ ρ) (ε : ℝ) :
    v.bid ε 0 0 v.a v.b v.c = v.center ε := by
  rw [Profile.bid,q.first_share,show share v.b v.c v.a=v.s from q.cycle.first_share,
    show share v.c v.a v.b=v.t from q.cycle.cycle.first_share]
  rfl

end BOne.Cell
