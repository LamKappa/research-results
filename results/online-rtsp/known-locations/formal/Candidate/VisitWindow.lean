import Candidate.AssignedTimes
namespace OnlineRTSP.Advance
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}

variable {tasks tasks' : V→Task V} {first l k pre : List V} {t : Rat}

omit [DecidableEq V] in
theorem AtEach.strip (a : AtEach d r tasks x time (pre++y::l)) :
    let stamp := arrives d tasks x time pre y
    Fits d r y stamp (tasks y) ∧ AtEach d r tasks y (stamp+(tasks y).2) l := by
  induction pre generalizing x time with
  | nil => rw [at_start];exact ⟨a.here,a.next⟩
  | cons z pre ih =>
    rw [List.cons_append] at a
    rw [arrives_cons];exact ih a.next

omit [DecidableEq V] in
theorem AtEach.notYet (a : AtEach d r tasks x time (pre++y::l)) (o : V)
    (b : t<arrives d tasks x time pre y) :
    Drive.throughTime t (column d tasks o x time (pre++y::l)).2=
      Drive.throughTime t (column d tasks y x time pre).2 := by
  obtain ⟨k,w⟩ := a.strip
  have q := Drive.carry_run y y d k.2
  have z := (q.finishes (Rat.add_le_add_left.mpr k.1)).thenRun (w.runs o)
  rw [column_head]
  exact Drive.through_ignore _ _ (z.future b)

omit [DecidableEq V] in
theorem AtEach.arrival (a : AtEach d r tasks x time (pre++y::l)) (o : V) :
    arrives d tasks x time pre y≤(column d tasks o x time (pre++y::l)).1 := by
  obtain ⟨k,w⟩ := a.strip
  have le := (w.runs o).later
  have nn := Rat.le_trans (Route.via_pos ..) k.1
  have eq : (column d tasks o x time (pre++y::l)).1=
      (column d tasks o y (arrives d tasks x time pre y+(tasks y).2) l).1 := by
    clear k w le nn a
    induction pre generalizing x time with
    | nil => rw [at_start];rfl
    | cons z pre ih =>
      rw [List.cons_append,column,arrives_cons]
      exact ih (x:=z) (time:=time+d.d x z+(tasks z).2)
  rw [eq];grind

omit [DecidableEq V] in
theorem untouched (a : AtEach d r tasks x time (pre++y::l))
    (a' : AtEach d r' tasks' x time (pre++y::k)) (o z : V)
    (match1 : ∀ u∈pre,tasks u=tasks' u) (early : t<arrives d tasks x time pre y) :
    Drive.throughTime t (column d tasks o x time (pre++y::l)).2 =
    Drive.throughTime t (column d tasks' z x time (pre++y::k)).2 := by
  have eq := column_pre d y x time match1
  have q := congrArg Prod.fst eq
  rw [column_cost,column_cost] at q
  have next : t<arrives d tasks' x time pre y := by unfold arrives at *;grind
  rw [a.notYet o early,a'.notYet z next,eq]

end OnlineRTSP.Advance

