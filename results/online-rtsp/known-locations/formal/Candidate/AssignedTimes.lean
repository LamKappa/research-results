import Candidate.PaidPrefix
namespace OnlineRTSP.Advance
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}

variable {tasks tasks' : V→Task V} {l k p0 : List V} {t : Rat}

def arrives (d : Space V) (tasks : V→Task V) (x : V) (time : Rat)
    (pre : List V) (y : V) :=
  time+via d x y pre+workOf tasks pre

def AtEach (d : Space V) (r : V→Rat) (tasks : V→Task V) (x : V) (time : Rat) (l : List V) :=
  ∀ pre y after, l=pre++y::after → Fits d r y (arrives d tasks x time pre y) (tasks y)

omit [DecidableEq V] in
theorem at_start (d : Space V) (tasks : V→Task V) (x : V) (time : Rat) (y : V) :
    arrives d tasks x time [] y=time+d.d x y := by
  rw [arrives,via_nil];exact Rat.add_zero _

omit [DecidableEq V] in
theorem arrives_cons (d : Space V) (tasks : V→Task V)
    (x : V) (time : Rat) (z : V) (pre : List V) (y : V) :
    arrives d tasks x time (z::pre) y=
    arrives d tasks z (time+d.d x z+(tasks z).2) pre y := by
  have k : workOf tasks (z::pre)=(tasks z).2+workOf tasks pre := rfl
  rw [arrives,arrives,via_step,k];grind

omit [DecidableEq V] in
theorem AtEach.here (h : AtEach d r tasks x time (y::l)) :
    Fits d r y (time+d.d x y) (tasks y) := by
  have v := h [] y l rfl
  rwa [at_start] at v

omit [DecidableEq V] in
theorem AtEach.next (h : AtEach d r tasks x time (y::l)) :
    AtEach d r tasks y (time+d.d x y+(tasks y).2) l := by
  intro pre z post eq
  have v := h (y::pre) z post (by rw [eq,List.cons_append])
  rwa [arrives_cons] at v

omit [DecidableEq V] in
theorem AtEach.runs (h : AtEach d r tasks x time l) (o : V) :
    let out := column d tasks o x time l
    Drive.Runs d r x time out.2 o out.1 := by
  induction l generalizing x time with
  | nil => exact Drive.move ..
  | cons y l ih =>
    have f := Drive.carry_run y y d h.here.2
    exact (Drive.move d r x y time).thenRun
      ((f.finishes (Rat.add_le_add_left.mpr h.here.1)).thenRun (ih h.next))

omit [DecidableEq V] in
theorem column_head (d : Space V) (tasks : V→Task V) (pre l : List V) (o x y : V)
    (time : Rat) :
    let stamp := arrives d tasks x time pre y
    (column d tasks o x time (pre++y::l)).2=
      (column d tasks y x time pre).2++
      (block d y stamp (tasks y)++(column d tasks o y (stamp+(tasks y).2) l).2) := by
  induction pre generalizing x time with
  | nil => rw [at_start];rfl
  | cons z pre ih =>
    simp only [List.cons_append,column,arrives_cons,List.append_assoc]
    rw [ih]

omit [DecidableEq V] in
theorem column_pre (d : Space V) (o x : V) (t : Rat) (e : ∀ y∈l,tasks y=tasks' y) :
    column d tasks o x t l=column d tasks' o x t l := by
  induction l generalizing x t with
  | nil => rfl
  | cons y l ih =>
    simp only [column,e y (.head _),ih y _ (fun i m => e i (.tail _ m))]

end OnlineRTSP.Advance

