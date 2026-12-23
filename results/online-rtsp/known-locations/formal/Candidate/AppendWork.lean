import Candidate.Departure
namespace OnlineRTSP.Controller
open Network Geo
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {m : MapData n} {p : Plan 0}

def LaterResult (J : Nat) (p : Plan 0) (m : MapData n) (e : Seed 0) (r : Calendar n) :=
  if m.ready J r then m.finalRide J r else p m e r

def firstRound (J : Nat) (p : Plan 0) : Plan 0 := fun m e r =>
  let z := LaterResult J p m e r
  (z.1,(m.outward J r).2.1++z.2)

structure ReturnRule (J : Nat) (p : Plan 0) (m : MapData n) : Prop where
  paid : ∀ e r, OnlineRTSP.Valid r → m.ready J r=false → m.ride J r (p m e r)
  known : ∀ e r r', OnlineRTSP.Valid r → OnlineRTSP.Valid r' → ∀ t, SameUntil r r' t →
    (m.outward J r).1 ≤ t → m.ready J r=false → m.ready J r'=false →
    Drive.throughTime t (p m e r).2=Drive.throughTime t (p m e r').2

namespace ReturnRule
variable (v : UnitInput m J) (small : m.routeCost≤45/100) (z : ReturnRule J p m)
include v small z

theorem actual (e : Seed 0) (r : Calendar n) (valid : OnlineRTSP.Valid r) :
    m.ride J r (LaterResult J p m e r) := by
  cases a : m.ready J r
  · rw [LaterResult,a];exact z.paid e r valid a
  · rw [LaterResult,a];exact MapData.last_paid v small a

theorem ends (e : Seed 0) (r : Calendar n) (valid : OnlineRTSP.Valid r) :
    Feasible m.data r (firstRound J p m e r) ∧
    (firstRound J p m e r).1≤219/100*OPT m.data r := by
  have q := z.actual v small e r valid
  have run := ((m.first v small).actual r).actual.valid
  refine ⟨⟨run.thenRun q.1,?_⟩,q.2.2⟩
  rw [firstRound,Drive.done_append];exact q.2.1

theorem future (e : Seed 0) (valid : OnlineRTSP.Valid r) (h : u<(m.outward J r).1) :
    Drive.throughTime u (firstRound J p m e r).2=Drive.throughTime u (m.shell J r) := by
  have q := z.actual v small e r valid
  exact (Drive.through_ignore u (m.outward J r).2.1 (q.1.future h)).trans
    ((m.first v small).before_end h).symm

theorem observed (e : Seed 0) : Visible (firstRound J p m e) := by
  intro r r' good good' t eq
  let a := m.first v small
  by_cases back : (m.outward J r).1≤t
  · cases yes : m.ready J r
    · obtain ⟨same,_,wait,_⟩ := MapData.same_post v small eq back yes
      simp only [firstRound,LaterResult,yes,wait,Bool.false_eq_true,ite_false,same]
      exact Drive.through_attach _ (z.known e r r' good good' t eq back yes wait)
    · have same : r=r' := by
        funext x
        exact (Drive.observance eq).equal
          (Rat.le_trans ((a.ready_all r).mp yes (some x)) back)
      rw [same]
  · have next : t<(m.outward J r').1 := by
      by_cases gone : (m.outward J r').1≤t
      · have known : m.outward J r'=m.outward J r :=
          (a.history (r:=r') (r':=r) (t:=t) (fun i => (eq i).symm) gone).1
        rw [known] at gone;contradiction
      · grind
    exact (z.future v small e good (by grind)).trans
      ((a.prelude_same eq).trans (z.future v small e good' next).symm)

theorem done : Point (firstRound J p) m (219/100) :=
  ⟨⟨z.observed v small,fun e r k => (z.ends v small e r k).1⟩,
    fun r k e => (z.ends v small e r k).2⟩

end ReturnRule

end OnlineRTSP.Controller

