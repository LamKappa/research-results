import Candidate.DepartedBits
import Candidate.ReturnUnique
namespace OnlineRTSP.Deterministic
open Network Geo

structure StartCase (J : Nat) where
  n : Nat
  data : Data n
  se : List (Ball (Site n))
  fine : Stage (Site n)
  coarse : Stage (Site n)
  line : List (Site n)
  cell : Cell
  count : Nat
  metric : Geometry (geometry data) (sites n) none se fine coarse (2*sparseFactor J)
  free : ZeroWork data
  near : Near (geometry data) (backbone (geometry data) (sites n) se coarse none) none line
  unit : totalPrice (geometry data) (sites n) se coarse=1
  small : via (geometry data) none none line ≤ 45/100
  allowed : AllowedTarget count (via (geometry data) none none line) cell.target

namespace StartCase
variable {J : Nat} (p : StartCase J)

def chosen := firstList (geometry p.data) (sites p.n) p.se p.coarse none p.cell p.line J
def trip (r : Calendar p.n) :=
  firstRun (geometry p.data) (sites p.n) p.se p.fine p.coarse none p.cell p.line J (reveal r)
def rest (r : Calendar p.n) :=
  returnedRings (geometry p.data) (sites p.n) p.se p.fine p.coarse none p.cell p.line J (reveal r)
def ready (r : Calendar p.n) :=
  (sites p.n).all (fun x => decide (reveal r x ≤ (p.trip r).1))

theorem actual (r : Calendar p.n) :
    OpeningFacts (geometry p.data) (sites p.n) p.se p.fine p.coarse none p.cell p.line J
      (reveal r) (OPT p.data r) (Geo.timetable p.data r) p.chosen (p.trip r) :=
  (p.metric.ran_first all_sites p.unit (dated_opt p.data r) p.near p.small p.allowed).1

theorem ready_all (r : Calendar p.n) : p.ready r=true ↔ ∀ x, reveal r x ≤ (p.trip r).1 := by
  simp only [ready,List.all_eq_true,all_sites,forall_const,decide_eq_true_eq]

def atBase (r : Calendar p.n) : Bit.Arrival J :=
  ⟨p.n,p.data,p.se,p.fine,p.coarse,p.line,Drive.done (p.trip r).2.1,p.rest r,p.cell,r,
    (p.trip r).1,p.metric,(p.actual r).returned.stock,p.unit⟩

def lastRide (r : Calendar p.n) :=
  closeTrip (geometry p.data) p.se p.coarse none (Drive.done (p.trip r).2.1)
    (p.rest r) p.line (reveal r) (p.trip r).1

def segment (r : Calendar p.n) :=
  (p.trip r).2.1 ++ (if p.ready r then (p.lastRide r).2 else [])

def nextOffer (r : Calendar p.n) := if p.ready r then none else some (p.atBase r).result

def output (r : Calendar p.n) :=
  (p.segment r,(p.trip r).1,Stored.save (sites p.n) (p.rest r),p.nextOffer r)

theorem closed (r : Calendar p.n) (yes : p.ready r=true) :
    Good p.data r (Drive.issue (p.segment r)) ∧
      makespan p.data (Drive.issue (p.segment r)) ≤ 219/100*OPT p.data r := by
  have done := (p.actual r).close p.metric all_sites (dated_opt p.data r)
    p.allowed.2.2.1 ((p.ready_all r).mp yes)
  have joined := (p.actual r).actual.valid.thenRun done.1
  rw [segment,ite_eq_left yes]
  apply Drive.complete p.free (joined.finishes done.2.2)
  rw [Drive.done_append];exact done.2.1

theorem next_ready (r : Calendar p.n) (no : p.ready r=false) : (p.atBase r).Conditions := by
  have h := p.actual r
  have late : ∃ v ∈ sites p.n, (p.trip r).1 < reveal r v := by
    apply Classical.byContradiction;intro none
    have e := (p.ready_all r).mpr (fun x => by
      have v : ¬ (p.trip r).1 < reveal r x := fun t => none ⟨x,all_sites x,t⟩
      grind)
    grind
  exact ⟨h.returned,h.actual.valid.later,late,fun _ m => h.actual.valid.released m,h.budget⟩

theorem history {r r' : Calendar p.n} {t : Rat}
    (same : SameUntil r r' t) (back : (p.trip r).1 ≤ t) :
    p.trip r=p.trip r' ∧ p.rest r=p.rest r' :=
  first_same p.metric all_sites p.unit (dated_opt p.data r) p.near p.small p.allowed
    (Drive.observance same) back

end StartCase
end OnlineRTSP.Deterministic
