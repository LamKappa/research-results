import BOne.CellProfile

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! The properties retained when first concentrating one
maximizing sequence and then sending its penalty to zero. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}

def Profile.height (v : Profile) := v.r*v.x+v.s*v.y+v.t*v.z
def Profile.sumSin (v : Profile) := sin v.a+sin v.b+sin v.c

structure Valid (v : Profile) (δ ρ : ℝ) : Prop where
  inside : Inside v δ
  pos : 0 < δ
  hρ : 0 < ρ
  high : ρ/2 ≤ v.height
  total : v.r+v.s+v.t=1
  sum : v.a+v.b+v.c=π
  rx : v.r*v.sumSin=sin v.a
  sy : v.s*v.sumSin=sin v.b
  tz : v.t*v.sumSin=sin v.c
  ax : v.α ≤ v.a
  by' : v.β ≤ v.b
  cz : v.γ ≤ v.c

variable {v : Profile} {p : ℕ → Profile}

theorem Profile.cycle_sin (v : Profile) : v.cycle.sumSin=v.sumSin := by
  unfold sumSin cycle
  dsimp
  ring

theorem Valid.cycle (h : Valid v δ ρ) : Valid v.cycle δ ρ := by
  refine ⟨h.inside.cycle,h.pos,h.hρ,?_,?_,?_,?_,?_,?_,h.by',h.cz,h.ax⟩
  · change ρ/2 ≤ v.s*v.y+v.t*v.z+v.r*v.x
    rw [add_comm _ (v.r*v.x),←add_assoc]
    exact h.high
  · change v.s+v.t+v.r=1
    linarith only [h.total]
  · change v.b+v.c+v.a=π
    linarith only [h.sum]
  · rw [v.cycle_sin];exact h.sy
  · rw [v.cycle_sin];exact h.tz
  rw [v.cycle_sin];exact h.rx

theorem triangle_shares {a b c r s t : ℝ} (h : Triangle a b c r s t) (e : r+s+t=1) :
    r*(sin a+sin b+sin c)=sin a := by
  linarith only [h.sines,h.cycle.cycle.sines,congrArg (· * sin a) e]

theorem Rich.valid {p : Sample K} {w : p.E} (q : Rich p w δ ρ C η ε) :
    Valid (p.photo w) δ ρ := by
  refine ⟨q.inside,q.m.hd,q.m.hr,q.high.le,p.d.sum,p.d.triangle.sum,
    triangle_shares p.d.triangle p.d.sum,?_,?_,p.d.angle,p.d.cycle.angle,p.d.cycle.cycle.angle⟩
  · change (p.photo w).cycle.r*(p.photo w).sumSin=sin (p.photo w).cycle.a
    rw [←Profile.cycle_sin]
    exact triangle_shares p.d.cycle.triangle p.d.cycle.sum
  change (p.photo w).cycle.cycle.r*(p.photo w).sumSin=sin (p.photo w).cycle.cycle.a
  rw [←Profile.cycle_sin,←Profile.cycle_sin]
  exact triangle_shares p.d.cycle.cycle.triangle p.d.cycle.cycle.sum

theorem Follows.height (h : Follows p v) :
    Approaches (fun n => (p n).height) v.height :=
  ((h.r.mul h.x).add (h.s.mul h.y)).add (h.t.mul h.z)

theorem approach_sin {f : ℕ → ℝ} {x : ℝ} (h : Approaches f x) :
    Approaches (fun n => sin (f n)) (sin x) := (continuous_sin.tendsto _).comp h

theorem Follows.sumSin (h : Follows p v) :
    Approaches (fun n => (p n).sumSin) v.sumSin :=
  ((approach_sin h.a).add (approach_sin h.b)).add (approach_sin h.c)

theorem Follows.preserve (h : Follows p v) (hi : Inside v δ) (D : ∀ n, Valid (p n) δ ρ) :
    Valid v δ ρ :=
  ⟨hi,(D 0).pos,(D 0).hρ,ge_of_tendsto h.height (Eventually.of_forall fun n => (D n).high),
    tendsto_nhds_unique_of_eventuallyEq ((h.r.add h.s).add h.t) tendsto_const_nhds
      (Eventually.of_forall fun n => (D n).total),
    tendsto_nhds_unique_of_eventuallyEq ((h.a.add h.b).add h.c) tendsto_const_nhds
      (Eventually.of_forall fun n => (D n).sum),
    tendsto_nhds_unique_of_eventuallyEq (h.r.mul h.sumSin) (approach_sin h.a)
      (Eventually.of_forall fun n => (D n).rx),
    tendsto_nhds_unique_of_eventuallyEq (h.s.mul h.sumSin) (approach_sin h.b)
      (Eventually.of_forall fun n => (D n).sy),
    tendsto_nhds_unique_of_eventuallyEq (h.t.mul h.sumSin) (approach_sin h.c)
      (Eventually.of_forall fun n => (D n).tz),
    le_of_tendsto_of_tendsto h.α h.a (Eventually.of_forall fun n => (D n).ax),
    le_of_tendsto_of_tendsto h.β h.b (Eventually.of_forall fun n => (D n).by'),
    le_of_tendsto_of_tendsto h.γ h.c (Eventually.of_forall fun n => (D n).cz)⟩

theorem choose_profile (D : ∀ n, Valid (p n) δ ρ) :
    ∃ v, Valid v δ ρ ∧ Follows p v := by
  obtain ⟨v,hv,h⟩ := compact_profiles (p:=p) (fun n => (D n).inside)
  exact ⟨v,h.preserve hv D,h⟩

end BOne.Cell
