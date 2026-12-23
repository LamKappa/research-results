import Candidate.JointState
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

theorem Starts.appointments (h : Starts m r C) :
    Geo.NamedPair m.d m.X m.o m.choice.1 m.choice.2.1 m.P m.Q :=
  Geo.appointments m.d (h.metric.todos m.done).1 h.selected

theorem Starts.prices (h : Starts m r C) : HeadRule.lengthTerms m.d m.o m.launch m.offer m.alternatives :=
  ⟨h.length,h.appointments.match1,h.appointments.match2⟩

def Positioned (m : Dock V) (a : Decision V) (tag : V→Bool) (r : V→Rat) :=
  Phase m.d m.X a.pre (m.before a tag) m.o a.pivot r m.time a.distance

theorem Funded.stations (q : Funded m r a) (h : Starts m r C) (tag : V→Bool) :
    Geo.LocatedList m.d m.pool m.seeds m.late m.o m.parts (m.stops a tag) :=
  q.order.settle.stops (q.order.assigned m.done tag) h.metric h.old h.all

theorem Funded.tail (q : Funded m r a) (h : Starts m r C) (f : Enclose.ClosedBook g)
    (dated : Geo.Dated m.d r m.pool m.o C p) (prefixRun : Positioned m a tag r) :
    Geo.FinalCost m.d m.o a.pivot r (m.stops a tag) (m.slow a tag)
      (m.ending g a tag r) (219/100*C) := by
  have nonnegative : 0≤m.launch.x := by
    exact h.launchNN
  have lb : 1≤staticAllowance*C := by have := h.lower;grind
  have funded := q.order.settle
  obtain ⟨earliest,last⟩ := q.route.budget_clock q.prices funded h.began (m.before a tag)
    (fun _ _ => rfl) (updated m.done m.X tag)
  exact verified_tail f h.strict h.metric h.all (q.stations h tag) dated h.old h.released
    h.began h.positive (Phase.starts prefixRun) q.route.leg h.lower h.upper h.paid
    h.near h.selected h.given h.prices q.deferred funded.columns.2.2.1 earliest last
    (funded.global (served:=updated m.done m.X tag) h.metric q.prices q.first lb)

theorem Funded.finished (q : Funded m r a) (h : Starts m r C) (f : Enclose.ClosedBook g)
    (dated : Geo.Dated m.d r m.pool m.o C p) (run : Positioned m a tag r) :
    Geo.ClosedBudget m.d r m.pool m.o m.done m.time (219/100*C) (m.execute g a tag r) := by
  have z := q.tail h f dated run
  have u := Phase.closes run
  refine ⟨u.1.thenRun z.closes,?_,z.paid⟩
  have k := (q.order.assigned m.done tag).serves h.metric h.old h.all h.once
    (charge a.lots (m.overhead a))
  rw [execute,Drive.done_append]
  exact ((u.2.append z.serves).append_left m.done).trans k

end OnlineRTSP.Advance.Dock

