import Candidate.Offline2087.LayerAll
import Candidate.Offline2087.PanelInput
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Price Payment

open Circle
structure Dial {I : Type} (n : I → Nat) (s : I → Expr) (V : I → Type)
    [∀ i, Codec (V i)] (r : ∀ i, Rotation (V i)) : Prop where
  positions : Ready n s (fun i => (r i).positions)
  chosen : Apply n s (fun i => (r i).chosen)
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {f : ∀ i, Offer.Flow (V i)} {w : ∀ i, Offer.Flow.WindowData (V i)}
    {x : ∀ i, V i} {e : ∀ i, Edge (V i)} {a : ∀ i, Tape (V i)}
    {t : ∀ i, ArcId (V i)} {p : I → Rat} {j : I → Nat}
    {o : ∀ i, V i → Bool} {R : ∀ i, Rotation (V i)} {z : I → Circle.Cell}

    {H p' : I → Rat} {l clocks : I → List Rat} {S : I → List Slot}
    {L : ∀ i, Layers (V i)}

theorem mid_code (a : Ready n s z) : Ready n s (fun i => mid (z i)) :=
  (a.fst.ratAdd a.snd).ratDiv (a.const 2)
theorem wrap_code (c : Ready n s H) (u : Ready n s p) (v : Ready n s p') :
    Ready n s (fun i => wrap (H i) (p i) (p' i)) := by
  have g := u.ratAdd v
  exact ((g.ratLt c).ite g (g.ratSub c)).same
    (fun i => by simp only [wrap,decide_eq_true_eq])

theorem rear_code (u : Ready n s p) : Ready n s (fun i => rear (p i)) :=
  (((u.const Tail.d).ratLe u).and (u.ratLt (u.const Tail.a))).same
    (fun i => by apply Bool.eq_iff_iff.mpr;simp only [rear,Bool.and_eq_true,decide_eq_true_eq])

theorem early_code (u : Ready n s p) : Ready n s (fun i => early (p i)) :=
  (((u.const 0).ratLe u).and (u.ratLt (u.const Tail.t₀))).same
    (fun i => by apply Bool.eq_iff_iff.mpr;simp only [early,Bool.and_eq_true,decide_eq_true_eq])

theorem cuts_code (h : Ready n s H) (u : Ready n s l) (v : Ready n s clocks) :
    Ready n s (fun i => Circle.cuts (H i) (l i) (clocks i)) := by
  apply Calc.use
  apply u.calc.flatMap (fun i p => (clocks i).flatMap (breaks (H i) p))
  intro y p ctx
  have r := h.pull Visit.i ctx
  apply (v.pull Visit.i ctx).calc.flatMap (fun i x => breaks (H i.i) i.a x)
  intro a x c
  have pos := p.use.pull Visit.i c
  have b := r.pull Visit.i c
  exact ((x.use.ratSub pos).cons (((b.ratAdd x.use).ratSub pos).cons
    ((b.ratSub pos).cons (c.nil _)))).calc

theorem phase_code (h : Ready n s H) (u : Ready n s l) (v : Ready n s S)
    (pos : ∀ i, 0<H i) :
    Ready n s (fun i => cells 0 (H i) (boardCuts (H i) (l i) (S i))) := by
  apply Circle.compute h _ pos
  apply cuts_code h u
  apply Calc.use
  apply v.calc.flatMap (fun _ x => labelCuts x.clock)
  intro y x ctx
  have c := (decode x).snd.snd.fst
  have left := (c.const Tail.t₀).ratMin c
  have right := (c.const Tail.a).ratMin ((c.const Tail.d).ratMax c)
  exact ((c.const Tail.t₀).cons ((c.const Tail.a).cons ((c.const Tail.d).cons
    (left.cons (right.cons (c.nil _)))))).calc

omit dv fv in
theorem Dial.pull (h : Dial n s V R) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Dial (fun j => n (k j)) y (fun j => V (k j)) (fun j => R (k j)) :=
  ⟨h.positions.pull k ctx,h.chosen.pull k ctx⟩

omit dv fv in
theorem Dial.phase (h : Dial n s V R) (c : Ready n s H) (u : Ready n s z) (v : Calc n s x) :
    Ready n s (fun i => atPhase (H i) ((R i).chosen (x i)) (z i)) :=
  wrap_code c (h.chosen.atArg v).use (mid_code u)

omit dv fv in
theorem Dial.turned (h : Dial n s V R) (d : Source n s V L) (c : Ready n s H)
    (u : Ready n s z) : Source n s V (fun i => turn (L i) (R i) (H i) (z i)) := by
  refine ⟨d.vertices,d.ports,d.root,d.labels,d.demand,d.price,?_⟩
  intro J y k x ctx p
  have a := (h.pull k ctx).phase (c.pull k ctx) (u.pull k ctx) p.snd
  have t := (decode p.fst).snd.snd.fst
  exact ((t.ratLe a).and ((early_code a).or (rear_code a))).calc

theorem Dial.table (h : Dial n s V R) (d : Source n s V L) (c : Ready n s H)
    (slt : Ready n s S) (pos : ∀ i, 0<H i) (ok : ∀ i, (L i).Good) :
    Calc n s (fun i => ((random (H i) (pos i) (boardCuts (H i) (R i).positions (S i))).combine
      (choices (ok i) (R i) (H i))).rows) := by
  have t := phase_code c h.positions slt pos
  apply t.calc.flatMap (fun i z => (turn (L i) (R i) (H i) z).all.map (Prod.mk z))
  intro y v ctx
  have a := (h.pull Visit.i ctx).turned (d.pull Visit.i ctx) (c.pull Visit.i ctx) v.use
  have q := a.all (fun j => Channel.turned (ok j.i) (R j.i) (H j.i) j.a)
  exact q.map (fun j => Prod.mk j.a) (fun l c => (v.pull Visit.i c).pair l)

end Offline2087.Channel
