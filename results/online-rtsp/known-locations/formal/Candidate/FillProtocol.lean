import Candidate.PayPoint
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Licensed.position (h : Licensed m r C) (q : Lawful m.requests m.order act) :
    let a := m.decisionAt r act
    Positioned m a (m.flags a r) r := by
  intro a
  have z := h.opened q
  have k := h.work q
  refine ⟨k.single,z.subset,z.clean,z.actual,h.ready q,fun _ v => k.nonnegative v,?_⟩
  intro y v off
  have p : (m.prepay r act y).1=[] := by rw [h.unpaid q v off]
  exact holds (fun _ => p) (fun _ => by simp [flags,off]) z.skipped off m.done m.rings

theorem Licensed.approved (h : Licensed m r C) (closed : entireD=true) :
    let a := m.decision r
    Positioned m a (m.flags a r) r :=
  h.position (h.chosen closed).2.1

def issue (m : Dock V) (g : Enclose.Book) (r : V→Rat) :=
  m.execute g (m.decision r) (m.flags (m.decision r) r) r

theorem Licensed.ends (h : Licensed m r C) (f : Enclose.ClosedBook g)
    (dated : Geo.Dated m.d r m.pool m.o C p) (closed : entireD=true) :
    Geo.ClosedBudget m.d r m.pool m.o m.done m.time (219/100*C) (m.issue g r) :=
  (h.selected_rule closed).finished h.toStarts f dated (h.approved closed)

end OnlineRTSP.Advance.Dock

