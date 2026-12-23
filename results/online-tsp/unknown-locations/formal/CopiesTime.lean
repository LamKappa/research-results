import Replay
namespace UnknownLocations.Reverse
open OnlineRTSP.Stack OnlineRTSP.Bit Cost
open Lift Observed
instance markCodec : Codec Mark := ⟨fun m => encode (m.group,m.site,m.leaf)⟩
instance markFaith : Faithful Mark where
  inj := by
    intro x y h
    have e : (x.group,x.site,x.leaf)=(y.group,y.site,y.leaf) := Faithful.inj h
    cases x;cases y;simp_all

variable {I : Type} {n : I → Nat} {s : I → Expr} {u : I → List Job}
    {v : I → List Mark} {x y : I → Mark} {d t : I → Rat} {j : I → Nat}

theorem canon_time {m : I → Static.Table} (a : Ready n s m) :
    Ready n s (fun i => canon (m i)) := by
  apply a.tail.unary.range.mapWith
  intro z i ctx
  have k := i.add (i.const 1)
  have row := ((a.tail.inMap ctx).index i).fromOpt (i.nil Rat)
  exact k.pair ((i.const (0:Rat)).pair (row.take k))

theorem scale_time (h : Ready n s u) : Ready n s (fun i => scale (u i)) :=
  (walk_time (h.const depot) (prim_time h)).ratDiv (h.const 2)

theorem twig_time (k : Nat) (h : Ready n s u) : Ready n s (fun i => twig (u i) k) :=
  (scale_time h).ratDiv ((h.const (2*(k:Rat))).ratMul h.length.ofNat)

theorem copies_time (idx : List Nat) (leaf : Bool) (h : Ready n s u) :
    Ready n s (fun i => copies (u i) idx leaf) := by
  apply (h.const idx).flatMap
  intro z j ctx
  apply (h.inMap ctx).mapWith
  intro w a ctx'
  exact (j.inMap ctx').pair (a.pair (a.const leaf))

theorem mark (h : Ready n s x) :
    Ready n s (fun i => ((x i).group,(x i).site,(x i).leaf)) := h

theorem projFee (hd : Ready n s d) (a : Ready n s x) :
    Ready n s (fun i => fee (d i) (x i)) :=
  (mark a).snd.snd.ite hd (hd.const 0)

theorem lift_time (hd : Ready n s d) (a : Ready n s x) (b : Ready n s y) :
    Ready n s (fun i => lifted (d i) (x i) (y i)) := by
  have f := (mark a).snd.fst
  have g := (mark b).snd.fst
  have sum := (distance f (hd.const depot)).ratAdd (distance g (hd.const depot))
  have alt := ((mark a).fst.eq (mark b).fst).ite (distance f g) sum
  have val := ((projFee hd a).ratAdd alt).ratAdd (projFee hd b)
  apply ((a.calc.eq b.calc).ite (a.const 0) val).same
  intro i;simp only [lifted,baseDist,rad,decide_eq_true_eq]

theorem index_eq {X : Type} [DecidableEq X] (x : X) (l : List X) : prior x l = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold prior at *
    by_cases e : a=x <;> simp [List.idxOf_cons,OnlineRTSP.countMarker,e,ih]

theorem code_time (hd : Ready n s d) (ht : Ready n s t) (a : Ready n s x)
    (h : Ready n s v) :
    Ready n s (fun i => code root (v i) (lifted (d i)) (when (t i)) (x i)) := by
  have list := (a.const root).cons h
  have scan := list.mapWith (fun i y => !decide (y=x i))
    (fun j ctx => (j.calc.eq (a.inMap ctx).calc).not)
  have k : Ready n s (fun i => (root::v i).idxOf (x i)) :=
    scan.marker.fst.same (fun _ => index_eq ..)
  have row := (list.take k).mapWith (fun i => lifted (d i) (x i))
    (fun y ctx => lift_time (hd.inMap ctx) (a.inMap ctx) y)
  have time := (mark a).snd.snd.ite ht (a.const 0)
  have j : Ready n s (fun i => Job.mk ((root::v i).idxOf (x i)) (when (t i) (x i))
      (((root::v i).take ((root::v i).idxOf (x i))).map (lifted (d i) (x i)))) :=
    k.pair (time.pair row)
  apply ((a.calc.eq (a.const root).calc).ite (a.const depot) j).same
  intro i; simp only [code,decide_eq_true_eq]

theorem input_time (hd : Ready n s d) (ht : Ready n s t) (h : Ready n s v) :
    Ready n s (fun i => serial (v i) (d i) (t i)) := by
  apply h.mapWith
  intro z x ctx
  exact code_time (hd.inMap ctx) (ht.inMap ctx) x (h.inMap ctx)

theorem parse_time (h : Ready n s v) (a : Ready n s u) :
    Ready n s (fun i => markOrder (v i) (u i)) := by
  apply a.mapWith
  intro z j ctx
  exact ((((h.const root).cons h).inMap ctx).index (job j).fst).fromOpt (h.const root |>.inMap ctx)

theorem marked_old (h : Ready n s v) (a : Ready n s u) :
    Ready n s (fun i => keepOld (v i) (u i)) := by
  apply Calc.use
  apply (parse_time h a).calc.filter
  intro z b _
  exact (mark b.use).snd.snd.not

theorem filter_time (h : Ready n s v) (a : Ready n s j) :
    Ready n s (fun i => groupOrder (j i) (v i)) := by
  have c := h.calc.filter (fun i m => decide (m.group=j i))
    (fun b ctx => (mark b.use).fst.eq (a.pull OnlineRTSP.Bit.Visit.i ctx))
  exact (c.use.mapWith (fun _ => Mark.site) (fun b _ => (mark b).snd.fst)).same
    (fun _ => (group_eq ..).symm)
end UnknownLocations.Reverse
