import Candidate.VisitWindow
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}
variable {served selected pre own P Q post pure delayed : List V} {tag : V→Bool}
    {trial : V→List V × List V} {mark : V→Rat} {stamp : V→Rat} {i j : V} {J : Nat}
variable {need : V→List V}

variable {tasks tasks' : V→Task V} {o0 : V} {l : List V}
omit [DecidableEq V] in
theorem compare_column (h : AtEach d r tasks x time l)
    (h' : AtEach d r' tasks' x time l) (o : V)
    (agree : ∀ pre y post, l=pre++y::post → arrives d tasks x time pre y≤now →
      tasks y=tasks' y) :
    Drive.throughTime now (column d tasks o x time l).2=
      Drive.throughTime now (column d tasks' o x time l).2 := by
  induction l generalizing x time with
  | nil => rfl
  | cons y l ih =>
    by_cases arrived : time+d.d x y≤now
    · have e := agree [] y l rfl (by rw [at_start];exact arrived)
      have q := h'.next
      rw [←e] at q
      have a := ih h.next q (fun pre z post eq v =>
        agree (y::pre) z post (by rw [eq,List.cons_append]) (by rw [arrives_cons];exact v))
      rw [column,column,←e]
      exact Drive.through_attach [Drive.go time y] (Drive.through_attach _ a)
    · have v : now<arrives d tasks x time [] y := by rw [at_start];grind
      exact untouched (pre:=[]) (l:=l) (k:=l) (y:=y) h h' o o
        (fun _ e => by contradiction) v

end OnlineRTSP.Advance

