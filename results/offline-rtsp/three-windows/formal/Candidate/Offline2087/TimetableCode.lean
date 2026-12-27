import Candidate.Offline2087.Proportion
import Candidate.Offline2087.PanelInput
namespace Offline2087.Pieces
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Channel
open Tail (t₀ t₁ t₂)
variable {I : Type} {n : I → Nat} {s : I → Expr} {i : I → Nat} {x y : I → Rat} {r : I → Slot}

theorem signature (v : Ready n s x) : Ready n s (fun i => Pieces.band (x i)) :=
  ((v.ratLt (v.const t₀)).ite (v.const (0:Nat)) ((v.ratLt (v.const t₁)).ite
    (v.const 1) ((v.ratLt (v.const t₂)).ite (v.const 2) (v.const 3)))).same
      (fun _ => by simp only [Pieces.band,decide_eq_true_eq])

theorem origin (a : Ready n s x) (b : Ready n s y) (u : Rat) :
    Ready n s (fun i => start (x i) (y i) u) := a.ratMax ((a.const u).ratMin b)

theorem encode_part (k : Ready n s i) (a : Ready n s x) (b : Ready n s y) :
    Ready n s (fun j => section4 (i j) (x j) (y j)) :=
  k.pair ((signature a).pair (a.pair (b.ratSub a)))

theorem four (k : Ready n s i) (a : Ready n s x) (r : Ready n s y) :
    Ready n s (fun j => pieces (i j) (x j) (y j)) := by
  have e := a.ratAdd r
  have x := origin a e t₀
  have y := origin a e t₁
  have z := origin a e t₂
  have m := (k.const 4).mul k
  exact (encode_part m a x).cons ((encode_part (m.add (m.const 1)) x y).cons
    ((encode_part (m.add (m.const 2)) y z).cons
      ((encode_part (m.add (m.const 3)) z e).cons (k.nil _))))

theorem part_code (k : Calc n s r) (a : Ready n s x) :
    Ready n s (fun i => portion (x i) (r i)) := by
  have w := decode k
  have u := w.fst
  have z := (u.mod (u.const 4)).eq (u.const 0)
  exact ((a.ratEq (a.const 0)).ite (z.ite (a.const 1) (a.const 0))
    (w.snd.snd.snd.ratDiv a)).same (fun _ => by simp only [portion,decide_eq_true_eq];rfl)
end Offline2087.Pieces

namespace Offline2087.Color.Supplied
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Offer Channel
open Offline2087.Program
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [c : ∀ i, Codec (C i)] [ec : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [v : ∀ i, Codec (V i)] [ev : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {a : ∀ i, System (C i) (V i)} {i : ∀ j, C j} {x : ∀ j, V j} {e : ∀ j, Edge (V j)}
    {u : I → Slot} {need : ∀ i, V i → Nat}
    {F : ∀ i, Fraction (C i) (V i)} {d : ∀ i, Space (V i)}

omit ev fv in
theorem rank (h : Supplied n s C V a) (v : Calc n s i) :
    Ready n s (fun j => (a j).rank (i j)) := (indexBits h.colors.data v).value

omit ev fv in
theorem clock (h : Supplied n s C V a) (v : Calc n s i) :
    Ready n s (fun j => (a j).moment (i j)) :=
  (Program.take h.colors.data (h.rank v)).sumOn h.charge

omit ev fv in
theorem plan (h : Supplied n s C V a) : Ready n s (fun j => (a j).plan) := by
  apply Calc.use
  apply h.colors.data.flatMap (fun j => (a j).subs)
  intro y p ctx
  have d := h.pull Visit.i ctx
  exact (Pieces.four (d.rank p) (d.clock p) (d.charge.atArg p).use).calc

omit ec fc ev fv in
theorem owner (h : Supplied n s C V a) (v : Calc n s u) :
    Calc n s (fun j => (a j).owner (u j)) := by
  have k := (decode v).fst
  exact (h.colors.data.index (k.div (k.const 4))).getD h.first

omit ec fc ev fv in
theorem share (h : Supplied n s C V a) (v : Calc n s u) :
    Ready n s (fun j => (a j).share (u j)) :=
  Pieces.part_code v (h.charge.atArg (h.owner v)).use

omit ev fv in
theorem source (h : Supplied n s C V a)
    (demand : Apply n s (fun i (x : C i × V i) => (F i).Y x.1 x.2))
    (price : Apply n s (fun i (x : C i × Edge (V i)) => (F i).X x.1 x.2)) :
    Source n s V (fun i => (a i).layers (F i) (need i)) := by
  refine ⟨h.points,h.via,h.start,h.plan,?_,?_,?_⟩
  · intro J y k x ctx p
    have t := h.pull k ctx
    have v := (demand.pull k ctx).atArg ((t.owner p.fst).pair p.snd)
    exact ((t.share p.fst).ratMul v.use).calc
  · intro J y k x ctx p
    have t := h.pull k ctx
    have v := (price.pull k ctx).atArg ((t.owner p.fst).pair p.snd)
    exact ((t.share p.fst).ratMul v.use).calc
  · intro J y k x ctx _
    exact (ctx.const false).calc
end Offline2087.Color.Supplied
