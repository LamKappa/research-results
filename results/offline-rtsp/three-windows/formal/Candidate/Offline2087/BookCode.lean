import Candidate.Offline2087.RetainCode
import Candidate.Offline2087.PageWidth
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program
namespace Ctx
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [ix : ∀ i, Program.Indexed (V i)]
    {f : ∀ i, Field (C i) (V i)} {S T : ∀ i, Side (V i)} {g h : ∀ i, Routes (C i) (V i)}
    {p : ∀ i, Post (C i) (V i)} {u : ∀ i, C i} {x : ∀ i, V i} {N : I → Nat}
    {R : ∀ i, List (Routes (C i) (V i))} {r : ∀ i, Book (C i) (V i)}
    {P : ∀ i, Query (C i) (V i)} {D : ∀ i, Methods (C i) (V i)}
    {k : ∀ i, StateKey (C i) (V i)} {l : ∀ i, List (Side (V i))}


omit dc fc in
theorem options (h : Ctx n s C V f) (K : Nat) (a : Calc n s T)
    (prev : Apply n s P) (b : Calc n s r) :
    Calc n s (fun i => Blocks.options (f i) K (P i) (r i) (T i)) := by
  have words := Program.allWords b (K+1)
  have cross := Program.allWords h.supplies.data (joins K)
  unfold Blocks.options
  apply words.flatMap
  intro y pieces ctx
  have l := pieces.map (fun _ => Prod.fst) (fun p _ => p.fst)
  have u := pieces.flatMap (fun _ => Prod.snd) (fun p _ => p.snd)
  have rem := (h.pull Visit.i ctx).rest (a.pull Visit.i ctx) l
  have old := (prev.pull Visit.i ctx).atArg rem
  apply (cross.pull Visit.i ctx).flatMap
  intro w edge k
  have sub := u.pull Visit.i k
  apply (old.pull Visit.i k).map
  intro z current q
  exact (edge.pull Visit.i q).append (current.append (sub.pull Visit.i q))

omit dc fc in
theorem candidates (h : Ctx n s C V f) (K : Nat) (a : Calc n s S) :
    Calc n s (fun i => Blocks.candidates (f i) (S i) K) :=
  a.cons (h.survey K a)

theorem pages (h : Ctx n s C V f) (nf : Unary n s N) (M K : Nat)
    (v : Calc n s S) (prev : Apply n s P) (b : Calc n s r) :
    Calc n s (fun i => Blocks.pages (f i) (N i) M K (P i) (S i) (r i)) := by
  apply (h.candidates K v).flatMap (fun i t =>
    (Blocks.keep (f i) t (N i) M (joinPins K)
      (Blocks.options (f i) K (P i) (r i) t)).map (Prod.mk t))
  intro y x ctx
  have u := h.pull Visit.i ctx
  have k := u.options K x (prev.pull Visit.i ctx) (b.pull Visit.i ctx)
  have t := u.keep (N:=fun j : Visit (fun i => Blocks.candidates (f i) (S i) K) => N j.i) (nf.asList.pull Visit.i ctx) M (joinPins K) x k
  exact t.map (fun j => Prod.mk j.a) (fun v q => (x.pull Visit.i q).pair v)

omit dc fc in
theorem bound (h : Ctx n s C V f) (nf : Unary n s N) (M K : Nat) (v : Calc n s S) :
    Bounded n (fun i => pageLimit (Bit.width (Program.universeOf (V i)))
      (Bit.width (Blocks.supplies (f i))) (capacity (f i))
      (Blocks.candidates (f i) (S i) K).length
      (Blocks.menu (f i) (N i) M (joinPins K)).length) := by
  have p := Bounded.const n 1
  have a := ((h.supplies.bound.plus p).times h.cap.bound).plus p
  have u := (h.index.bound.plus a).plus p
  have t := (h.candidates K v).asDisplay.num.bound
  have k := (h.menu nf M (joinPins K)).asDisplay.num.bound
  exact ((u.plus p).times (t.times k)).plus p

theorem collect (h : Ctx n s C V f) (good : ∀ i, Regular (f i))
    (nf : Unary n s N) (M K : Nat) (prev : Apply n s P) (v : Calc n s S) :
    Calc n s (fun i => Blocks.collect (f i) (N i) M K (P i) (S i)) := by
  have u := (h.land v).asDisplay.num.plus (v:=fun _ => 1) (nf.asList.const [()])
  have nil : Calc n s (fun i => ([] : Book (C i) (V i))) := PT.const h.points.data.input .tip
  have r : Calc n s (fun i => run (f i) (N i) M K (P i) (S i)
      ((Blocks.land (f i) (S i)).length+1)) := by
    apply u.loop (f:=fun i => Blocks.pages (f i) (N i) M K (P i) (S i)) nil
      (h.bound nf M K v) (fun i k _ => run_width (good i) _ _ _ _ _ k)
    intro J y k t _ ctx old
    exact (h.pull k ctx).pages (N:=fun j => N (k j)) (nf.asList.pull k ctx) M K (v.pull k ctx)
      (prev.pull k ctx) old
  exact r.map (fun _ => Prod.snd) (fun p _ => p.snd)

omit dc fc in
theorem zero (h : Ctx n s C V f) (K : Nat) (v : Calc n s S) (prev : Apply n s P) :
    Calc n s (fun i => Blocks.zero (f i) K (P i) (S i)) := by
  apply (h.survey K v).flatMap (fun i t =>
    (P i t).flatMap fun g => (P i (Blocks.rest (S i) [t])).map fun q => g++q)
  intro y a ctx
  have p := prev.pull Visit.i ctx
  have l := p.atArg a
  have r := p.atArg ((h.pull Visit.i ctx).rest (v.pull Visit.i ctx) a.singleton)
  apply l.flatMap
  intro z x k
  apply (r.pull Visit.i k).map
  intro w b m
  exact (x.pull Visit.i m).append b
end Ctx
end Offline2087.Blocks
