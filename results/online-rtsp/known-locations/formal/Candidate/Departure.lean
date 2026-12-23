import Candidate.OpeningMap
import Candidate.OuterPolicy
namespace OnlineRTSP.Controller
open Network Geo Deterministic
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

namespace MapData
variable {m : MapData n} {e : Seed 0} {p : Controller.Plan 0}

def outward (m : MapData n) (J : Nat) (r : Calendar n) :=
  firstRun (geometry m.data) (sites n) m.balls m.start m.stop none m.leaf.1 m.line J (reveal r)

def leftovers (m : MapData n) (J : Nat) (r : Calendar n) :=
  returnedRings (geometry m.data) (sites n) m.balls m.start m.stop none m.leaf.1 m.line J (reveal r)

def ready (m : MapData n) (J : Nat) (r : Calendar n) :=
  (sites n).all (fun x => decide (reveal r x≤(m.outward J r).1))

def finalRide (m : MapData n) (J : Nat) (r : Calendar n) :=
  closeTrip (geometry m.data) m.balls m.stop none (Drive.done (m.outward J r).2.1)
    (m.leftovers J r) m.line (reveal r) (m.outward J r).1

def shell (m : MapData n) (J : Nat) (r : Calendar n) :=
  (m.outward J r).2.1 ++ (if m.ready J r then (m.finalRide J r).2 else [])

def post (m : MapData n) (J : Nat) (r : Calendar n) :=
  arrivalPlan (geometry m.data) (sites n) m.balls m.start m.stop none (Drive.done (m.outward J r).2.1)
    m.line (m.leftovers J r) m.leaf.1 (reveal r) (m.outward J r).1 J

def groups (m : MapData n) (J : Nat) (r : Calendar n) :=
  reportAt (geometry m.data) (sites n) m.balls m.stop none (Drive.done (m.outward J r).2.1)
    (m.leftovers J r)

def launch (m : MapData n) (J : Nat) (r : Calendar n) :=
  timedLaunch (geometry m.data) (sites n) m.balls m.stop none (Drive.done (m.outward J r).2.1)
    m.line J (m.leftovers J r) m.leaf.1 (m.outward J r).1

def ride (m : MapData n) (J : Nat) (r : Calendar n) (out : Rat × Drive.Script (Site n)) :=
  Drive.Runs (geometry m.data) (reveal r) none (m.outward J r).1 out.2 none out.1 ∧
    (Drive.done (m.outward J r).2.1 ++ Drive.done out.2).Perm (sites n) ∧
    out.1≤219/100*OPT m.data r

theorem last_paid (v : UnitInput m J) (small : m.routeCost≤45/100) (all : m.ready J r=true) :
    m.ride J r (m.finalRide J r) := by
  let a := m.first v small
  exact (a.actual r).close a.metric all_sites (dated_opt a.data r) a.allowed.2.2.1
    ((a.ready_all r).mp all)

theorem offer_valid (v : UnitInput m J) (small : m.routeCost≤45/100) (no : m.ready J r=false) :
    ((m.first v small).atBase r).Guarantee :=
  Bit.Arrival.sound _ ((m.first v small).next_ready r no)

theorem same_post (v : UnitInput m J) (small : m.routeCost≤45/100)
    {r' : Calendar n} (same : SameUntil r r' u) (atHome : (m.outward J r).1≤u)
    (no : m.ready J r=false) :
    m.outward J r=m.outward J r' ∧ m.leftovers J r=m.leftovers J r' ∧
    m.ready J r'=false ∧ m.post J r=m.post J r' := by
  let a := m.first v small
  have x := a.history (r:=r) (r':=r') same atHome
  have e : a.ready r'=false := (a.same_ready same atHome).symm.trans no
  have z := a.same_delivery (r:=r) (r':=r') same atHome
  have w : a.ready r=false := no
  unfold StartCase.nextOffer at z
  rw [w,e] at z
  exact ⟨x.1,x.2,e,Option.some.inj z⟩

end MapData

end OnlineRTSP.Controller

