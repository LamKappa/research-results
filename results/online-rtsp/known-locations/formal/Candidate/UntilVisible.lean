import Candidate.PlainPrefix
import Candidate.VisibleRide
import Candidate.StableDecision
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Locked (h : Licensed m r C) (closed : entireD=true)
    (v : m.time≤now) (late : now<m.signal r) (f : Enclose.ClosedBook g) :
    Drive.throughTime now (m.issue g r).2=Drive.throughTime now (m.defaultRide r).2 := by
  have legal := (h.chosen closed).2.1
  have can := h.approved closed
  let a := m.decision r
  have work : Positioned m a (m.flags a r) r := can
  have stop : ∃ i,(m.pick r).stop=some i := by
    cases e : (m.pick r).stop with
    | none => rw [signal,e,due] at late;grind
    | some i => exact ⟨i,rfl⟩
  obtain ⟨i,site⟩ := stop
  obtain ⟨pre,post,p⟩ := List.append_of_mem (h.trigger_mem legal site).2
  have eq : a.pre=pre++m.chair i::post := p
  have early : now<arrives m.d (m.before a (m.flags a r)) m.o m.time pre (m.chair i) := by
    rw [show arrives m.d (m.before a (m.flags a r)) m.o m.time pre (m.chair i)=m.signal r
      from h.event_clock legal site p]
    exact late
  have run := Phase.ready work
  rw [eq] at run
  have z := run.arrival (pre:=pre) (l:=post) (y:=m.chair i) a.pivot
  rw [column_cost,←eq] at z
  have before : now<m.slow a (m.flags a r) := by
    have fund := Phase.reserved work
    have credit : workOf (m.before a (m.flags a r)) a.pre≤workOf (m.before a (m.flags a r)) m.X :=
      order_sum (Phase.once work) (Phase.localSites work) (Phase.unique work) (Phase.budget work)
    unfold slow handover;grind
  change Drive.throughTime now (m.execute g a (m.flags a r) r).2=_
  dsimp only [execute]
  rw [Drive.through_ignore _ _ (empty_end f h.toStarts (h.selected_rule closed) _ before)]
  obtain ⟨t,m0⟩ := (h.advanced legal).1
  rw [p,List.append_assoc,List.cons_append] at m0
  have base := h.reference_ready
  rw [←m0] at base
  unfold preRun defaultRide
  rw [eq,←m0]
  exact untouched (pre:=pre) (l:=post) (k:=post++t) (y:=m.chair i)
    run base _ _ (h.no_action_yet legal site p) early

end OnlineRTSP.Advance.Dock

