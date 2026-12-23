import Candidate.AcceptBefore
namespace OnlineRTSP.Advance
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}

abbrev Task (V : Type) := List V × Rat

def block (d : Space V) (x : V) (time : Rat) (v : Task V) :=
  Drive.carry d x x time v.1

def column (d : Space V) (tasks : V → Task V) (endAt : V) :
    V → Rat → List V → Rat × Drive.Script V
  | x,t,[] => (t+d.d x endAt,[Drive.go t endAt])
  | x,t,y::l =>
    let start := t+d.d x y
    let e := column d tasks endAt y (start+(tasks y).2) l
    (e.1,Drive.go t y :: (block d y start (tasks y) ++ e.2))

def workOf (tasks : V → Task V) (l : List V) := sumOn l (fun x => (tasks x).2)

def Fits (d : Space V) (r : V→Rat) (x : V) (stamp : Rat) (task : Task V) : Prop :=
  via d x x task.1≤task.2 ∧ ∀ v∈task.1,r v≤stamp

variable {tasks : V→Task V} {l : List V} {t : Rat}

omit [DecidableEq V] in
theorem column_cost (d : Space V) (tasks : V→Task V) (o x : V) (l : List V) (time : Rat) :
    (column d tasks o x time l).1=time+via d x o l+workOf tasks l := by
  induction l generalizing x time with
  | nil => simp [column,via_nil,workOf,sumOn,Rat.add_zero]
  | cons y l ih =>
    rw [column];dsimp only;rw [ih,via_step]
    have k : workOf tasks (y::l)=(tasks y).2+workOf tasks l := rfl
    rw [k];grind

omit [DecidableEq V] in
theorem column_done (d : Space V) (tasks : V→Task V) (o x : V) (l : List V) (time : Rat) :
    Drive.done (column d tasks o x time l).2=l.flatMap (fun y => (tasks y).1) := by
  induction l generalizing x time with
  | nil => rfl
  | cons y l ih =>
    let u := time+d.d x y
    change Drive.done (block d y u (tasks y) ++ (column d tasks o y (u+(tasks y).2) l).2)=_
    rw [Drive.done_append,block,Drive.carry_done,ih,List.flatMap_cons]

omit [DecidableEq V] in
theorem column_runs (o x : V) (h : ∀ y∈l, Fits d r y time (tasks y)) :
    Drive.Runs d r x time (column d tasks o x time l).2 o (column d tasks o x time l).1 := by
  induction l generalizing x time with
  | nil => exact Drive.move ..
  | cons y l ih =>
    obtain ⟨lim,ready⟩ := h y (.head _)
    have a := d.pos x y
    have b := Route.via_pos d y y (tasks y).1
    have f := Drive.carry_run y y d (r:=r) (t:=time+d.d x y) (l:=(tasks y).1)
      (fun i m => by have := ready i m;grind)
    have g := ih y (time:=time+d.d x y+(tasks y).2) (by
      intro z mz
      have t := h z (.tail _ mz)
      exact ⟨t.1,fun i m => by have := t.2 i m;grind⟩)
    exact (Drive.move d r x y time).thenRun ((f.finishes
      (Rat.add_le_add_left.mpr lim)).thenRun g)

end OnlineRTSP.Advance

