import Candidate.StopHistory
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

theorem reenact (w : Record16) (c : Cash) (child : Halves) (l : List Action)
    (o : List Nat) (earlier after : List (Option Index)) (a : Action)
    (no : ∀ i∈earlier,trialHere w c child l o i=none)
    (yes : trialHere w c child l o a.stop=some a) :
    Deterministic.visit w c child l o (earlier++a.stop::after)=some a := by
  induction earlier with
  | nil => rw [List.nil_append,Deterministic.visit,yes]
  | cons i t ih =>
    rw [List.cons_append,Deterministic.visit,no i (.head _)]
    exact ih (fun _ k => no _ (.tail _ k))

def signal (m : Dock V) (r : V→Rat) := m.due (m.pick r).stop

theorem Licensed.triggered (h : Licensed m r C) (closed : entireD=true)
    (same : Drive.See r r' now) (when0 : m.signal r≤now) :
    m.pick r=m.pick r' := by
  obtain ⟨w,a,earlier,after,g,sel,_,_,steps,prior,ok⟩ := h.plan closed
  have isA : m.pick r=a := by
    have e : m.trialMenu r=some a := sel
    rw [pick,e];rfl
  rw [signal,isA] at when0
  have order := h.sorted
  rw [steps,List.pairwise_append] at order
  have before (i : Option Index) (mi : i∈earlier) :
      trialHere m.status (m.cashAt r') m.halvesAt (deck m.requests w) m.order i=none := by
    have late : m.due i≤now := Rat.le_trans (order.2.2 i mi a.stop (.head _)) when0
    have mem : i∈timetable m.order := by rw [steps];exact List.mem_append_left _ mi
    rw [←h.trial_fixed same mem late]
    exact prior i mi
  have hit : a.stop∈timetable m.order := by rw [steps];exact List.mem_append_right _ (.head _)
  have end0 : trialHere m.status (m.cashAt r') m.halvesAt (deck m.requests w) m.order a.stop=some a := by
    rw [←h.trial_fixed same hit when0]
    exact ok
  rw [isA,pick,trialMenu,stationPlan,g,Option.bind_some,steps,
    reenact _ _ _ _ _ _ _ _ before end0]
  rfl

end OnlineRTSP.Advance.Dock

