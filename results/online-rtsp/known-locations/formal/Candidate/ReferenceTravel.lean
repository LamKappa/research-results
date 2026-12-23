import Candidate.ReadyChoice
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

def baseline (m : Dock V) (x : V) : Task V :=
  if x∈m.Q then ([],0) else (Geo.jobsAt m.d m.seeds m.late m.done m.left x,m.groups.residual x)

def former (m : Dock V) (x : V) := m.P.takeWhile (fun y => decide (y≠x))
def reading (m : Dock V) (x : V) := arrives m.d m.baseline m.o m.time (m.former x) x
def realized (m : Dock V) (r : V→Rat) (x : V) :=
  min (m.tariff.old x) (Refill.quote m.d m.pool x (m.rings x) r (m.reading x))

def live (m : Dock V) (r : V→Rat) : Point := fun i =>
  if i.val∈m.order then m.realized r (m.chair i) else 0

theorem Certified.clocking (h : Certified m r C) (x : V) :
    m.time+m.d.d m.o x≤m.reading x := by
  have nn : 0≤workOf m.baseline (m.former x) := by
    apply nn_sum
    intro v _
    rw [baseline];split
    · exact Rat.le_refl
    · exact h.book.residual_nonneg v
  have := held_amount m.d m.o x (m.former x)
  unfold reading arrives;grind

theorem Starts.alpha (h : Starts m r C) (inP : x∈m.P) :
    Refill.Standing m.pool (m.parts x) (m.rings x) x := by
  have k := Geo.active_subset m.d m.pool m.seeds m.late m.o m.done (h.appointments.fit1 inP)
  exact (h.old.station (charge:=fun _ => 0) h.metric h.all k).1

theorem Certified.limited (h : Certified m r C) (on : x∈m.P) :
    0≤m.realized r x ∧ m.realized r x≤m.tariff.old x := by
  have c := (h.toStarts.alpha on).measured m.d r (m.reading x)
  have nn : 0≤m.tariff.old x := h.early.pick.caps.old_nonneg _
  unfold realized;grind

theorem Licensed.observed (h : Licensed m r C) :
    Observation m.groups m.launch m.offer m.order (m.live r) := by
  refine ⟨h.toStarts.attend,fun i => h.absent,?_⟩
  intro i
  by_cases q : i.val∈m.order
  · obtain ⟨v,_,k⟩ := (m.is_heard i).mp q
    have u := (h.identify v).2.1
    rw [live,ite_eq_left q,u];exact h.limited k
  · have z := h.early.pick.legal.2.1 i
    rw [live,ite_eq_right q]
    exact ⟨Rat.le_refl,z⟩

theorem Licensed.plan (h : Licensed m r C) (closed : entireD=true) :
    ActionWitness m.requests m.order m.status (actualPrices m.offer (m.live r))
      (halves m.groups m.tariff) := by
  obtain ⟨v,q⟩ := h.picked
  exact (decision_on_groups m.groups m.tariff closed h.mass h.balance rfl h.book h.early.pick.caps
    h.small h.cash h.early.pick.legal h.pay q h.observed).1

end OnlineRTSP.Advance.Dock

