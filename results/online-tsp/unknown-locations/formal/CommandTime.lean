import Checkpoint

namespace UnknownLocations.Checkpoint
open OnlineRTSP.Stack OnlineRTSP.Bit
open Cost (distance drive_time walk_time prim_time)
variable {I : Type} {n : I → Nat} {s : I → Expr}
    {f : I → First} {g : I → Second} {x : I → Job} {l : I → List Job} {t : I → Rat}

theorem date_time (xs : Ready n s l) : Ready n s (fun i => date (l i)) :=
  (Cost.job (xs.headD (xs.const depot))).snd.fst

theorem head_time (a : Ready n s t) (h : Ready n s l) :
    Ready n s (fun i => headCmd (t i) (l i)) :=
  a.pair ((a.const depot).pair ((drive_time a h).pair
    ((tip_time h).pair (a.ratAdd (spent_time h)))))

theorem return_time (v : Ready n s x) (a : Ready n s t) (h : Ready n s l) :
    Ready n s (fun i => returnCmd (x i) (t i) (l i)) := by
  have d := distance (a.const depot) v
  have actual : Ready n s (fun i => drive (x i) (t i) (l i)) :=
    (drive_time (a.ratSub d) (v.cons h)).tail.same (fun i => by
      simp only [drive,List.tail_cons];congr 1;grind)
  exact a.pair (v.pair (actual.pair ((a.const depot).pair (a.ratAdd (walk_time v h)))))

structure Posted (n : I → Nat) (s : I → Expr) (f : I → First) : Prop where
  stop : Ready n s (fun i => (f i).v)
  pause : Ready n s (fun i => (f i).pause)
  rest : Ready n s (fun i => (f i).rest)
  first : Ready n s (fun i => (f i).firstCmd)
  normal : Ready n s (fun i => (f i).normal)
  home : Ready n s (fun i => (f i).home)

theorem first_time (a : Ready n s (fun i => (f i).A)) : Posted n s f := by
  have route : Ready n s (fun i => (f i).tour) :=
    plan_time (fun i => (f i).cal) (fun _ => .head _) (fun _ => List.Subset.refl _) a (a.const depot) a
  have h := walk_time (a.const depot) route
  have p := split_time route h
  have lead := head_time (date_time a) p.fst
  have endAt := tip_time p.fst
  have pause := (date_time a).ratAdd (((a.const (11:Rat)).ratMul h).ratDiv (a.const (18:Rat)))
  have tailCmd := return_time endAt pause p.snd
  exact ⟨endAt,pause,p.snd,lead,lead.cons (tailCmd.cons (a.nil Cmd)),
    pause.ratAdd (walk_time endAt p.snd)⟩

theorem second_time (a : Ready n s (fun i => (g i).A)) (b : Ready n s (fun i => (g i).B)) :
    Ready n s (fun i => (g i).agenda) := by
  have u := first_time (f:=fun i => (g i).toFirst) a
  have rp := plan_time (fun i => (g i).all) (fun i => (g i).vertex)
    (fun i => (g i).needed) (a.append b) u.stop (u.rest.append b)
  have fresh := u.first.cons ((return_time u.stop u.pause rp).cons (a.nil Cmd))
  have last := return_time (a.const depot) ((date_time b).ratMax u.home) (prim_time b)
  have afterHome := u.normal.append (last.cons (a.nil Cmd))
  exact (((date_time b).ratLe u.pause).ite fresh afterHome).same
    (fun i => by simp only [decide_eq_true_eq,Second.agenda];rfl)

#print axioms second_time
end UnknownLocations.Checkpoint
