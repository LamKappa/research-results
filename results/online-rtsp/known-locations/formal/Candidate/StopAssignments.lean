import Candidate.FullBoard
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {act : Action}

def pivotOf (m : Dock V) : Action → Option V
  | .front _ _ j _ _ => some (m.chair j)
  | _ => none

def following (m : Dock V) (x : V) := (m.P.dropWhile (fun y => decide (y≠x))).tail

abbrev Handoff (V : Type) := List V × List V × List V × V × Rat

def hand (m : Dock V) (act : Action) : Handoff V :=
  match m.pivotOf act with
  | none => (m.P,Geo.exclusive m.P m.Q,m.Q,m.choice.1,m.offer.first)
  | some x => (m.former x++[x],Geo.exclusive (m.former x) m.Q,
      Geo.frontLine x (m.following x) m.Q,x,via m.d m.o x (m.former x))

def decisionAt (m : Dock V) (r : V→Rat) (act : Action) : Decision V :=
  let q := m.hand act
  ⟨m.trimmedTest r act,actionHead act,m.amounts r act,q.1,q.2.1,q.2.2.1,m.prepay r act,
    q.2.2.2.1,q.2.2.2.2⟩

def decision (m : Dock V) (r : V→Rat) := m.decisionAt r (m.pick r)

theorem split_line (l : List V) (member : x∈l) :
    l=l.takeWhile (fun y => decide (y≠x))++x::(l.dropWhile (fun y => decide (y≠x))).tail := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : y=x
    · subst x;simp [List.takeWhile,List.dropWhile]
    · have w : x∈l := (List.mem_cons.mp member).resolve_left (Ne.symm e)
      simpa [List.takeWhile,List.dropWhile,e] using (ih w)

theorem old_front (m : Dock V) (v : x∈m.P) :
    m.P=m.former x++x::m.following x := split_line _ v

theorem valid_head {k j : Index} (u : k.val∈m.order) (v : NextHead m.order k j) :
    j.val∈m.order := v.elim (fun e => e ▸ u) And.left

theorem Licensed.opened (h : Licensed m r C) (z : Lawful m.requests m.order act) :
    Bridge m.d m.o m.offer (m.firstCheck r act).entry m.X (m.hand act).1
      (m.hand act).2.1 (m.hand act).2.2.1 (m.hand act).2.2.2.1 (m.hand act).2.2.2.2 := by
  have p := h.toStarts.appointments
  have nd := (h.metric.todos m.done).1
  have closed := bridge_back (offer:=m.offer) p nd rfl rfl
  cases act with
  | direct | child | bulk | keep | mix | measured => exact closed
  | front t k j q f =>
    have u := (h.at_observer (valid_head z.1 z.2.1)).2.1
    exact bridge_front p nd rfl rfl (m.old_front u) _

end OnlineRTSP.Advance.Dock

