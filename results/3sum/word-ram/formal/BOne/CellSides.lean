import BOne.CellAdmissible

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Sine shares on the closed parameter domain. At a boundary
angle the opposite weight vanishes. The other two weights are halves. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}
variable {v : Profile}
namespace Valid
variable (h : Valid v δ ρ)
include h

theorem lt_pi : v.a < π := by linarith only [h.inside.a.2,h.pos]
theorem sine_nn : 0 ≤ sin v.a := sin_nonneg_of_nonneg_of_le_pi h.inside.a.1 h.lt_pi.le
theorem sine_positive : 0 < v.sumSin := by
  have h1 := h.sine_nn
  have h2 : 0 ≤ sin v.b := h.cycle.sine_nn
  have h3 : 0 ≤ sin v.c := h.cycle.cycle.sine_nn
  have hb : v.b < π := h.cycle.lt_pi
  unfold Profile.sumSin
  rcases h.inside.a.1.eq_or_lt with ha|ha
  · have h' : 0 < v.b := by linarith only [h.sum,ha,h.pos,h.inside.c.2]
    linarith only [h1,h3,sin_pos_of_pos_of_lt_pi h' hb]
  linarith only [h2,h3,sin_pos_of_pos_of_lt_pi ha h.lt_pi]

theorem first_share : Tilt.share v.a v.b v.c = v.r :=
  (div_eq_iff h.sine_positive.ne').mpr h.rx.symm

theorem side : 0 < v.a ↔ 0 < v.r := by
  constructor
  · intro ha
    rw [←h.first_share]
    exact div_pos (sin_pos_of_pos_of_lt_pi ha h.lt_pi) h.sine_positive
  intro hr
  apply h.inside.a.1.lt_of_ne
  intro he
  have hh := mul_pos hr h.sine_positive
  rw [h.rx,←he,sin_zero] at hh
  exact lt_irrefl _ hh

theorem half (ha : v.a=0) : v.r=0 ∧ v.s=1/2 ∧ v.t=1/2 ∧ 0 < v.y+v.z := by
  have hr := le_antisymm (not_lt.mp (fun hr => ha.not_gt (h.side.mpr hr))) h.inside.r.1
  have he : v.c=π-v.b := by linarith only [h.sum,ha]
  have hst : v.s=v.t := by
    apply mul_right_cancel₀ h.sine_positive.ne'
    rw [h.sy,h.tz,he,sin_pi_sub]
  have hs : v.s=1/2 := by linarith only [h.total,hr,hst]
  have ht := h.high
  unfold Profile.height at ht
  rw [hr,←hst,hs] at ht
  exact ⟨hr,hs,hst.symm.trans hs,by linarith only [ht,h.hρ]⟩
end Valid

structure Interior (v : Profile) (δ ρ : ℝ) : Prop extends Valid v δ ρ where
  pa : 0 < v.a
  pb : 0 < v.b
  pc : 0 < v.c

theorem Interior.cycle (h : Interior v δ ρ) : Interior v.cycle δ ρ :=
  ⟨h.toValid.cycle,h.pb,h.pc,h.pa⟩

theorem Interior.triangle (h : Interior v δ ρ) :
    Triangle v.a v.b v.c v.r v.s v.t := by
  have h1 := (share_trial (a:=v.a) (b:=v.b) (c:=v.c) ⟨h.pa,h.lt_pi⟩
    ⟨h.pb,h.cycle.lt_pi⟩ ⟨h.pc,h.cycle.cycle.lt_pi⟩ h.sum).1
  rw [h.first_share,show Tilt.share v.b v.c v.a=v.s from h.cycle.first_share,
    show Tilt.share v.c v.a v.b=v.t from h.cycle.cycle.first_share] at h1
  exact h1

theorem Series.interior (D : Series K δ ρ C ε) (hv : Valid v δ ρ)
    (h : Follows D.photos v) : Interior v δ ρ := by
  have hm := (D.valid 0).m.hc
  have he := (D.valid 0).eps
  have ht : 0 < C*ε^2 := by positivity
  refine ⟨hv,hv.side.mpr (ht.trans_le ?_),hv.cycle.side.mpr (ht.trans_le ?_),
    hv.cycle.cycle.side.mpr (ht.trans_le ?_)⟩
  · exact ge_of_tendsto h.r (Eventually.of_forall fun n => (D.valid n).weight.le)
  · exact ge_of_tendsto h.s (Eventually.of_forall fun n => (D.valid n).cycle.weight.le)
  exact ge_of_tendsto h.t (Eventually.of_forall fun n => (D.valid n).cycle.cycle.weight.le)

end BOne.Cell
