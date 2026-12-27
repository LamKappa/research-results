import Candidate.Offline2087.ArcSize
import Candidate.Offline2087.MaskProgram

namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota (Side)
section
variable {V : Type}
def showPins (p : Pins V) := (p.hi,p.lo,p.left,p.right)
scoped instance pinsCodec [Codec V] : Codec (Pins V) := ⟨fun p => encode (showPins p)⟩
end

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs : ∀ i, List (V i)} {z : ∀ i, Cap (V i)} {p o : ∀ i, V i}
    {r : ∀ i, V i → Rat} {e : ∀ i, Edge (V i)}
    {pins : ∀ i, Pins (V i)} {prob : ∀ i, Probe (V i)}

omit dv fv in
theorem show_pins (h : Calc n s pins) : Calc n s (fun i => showPins (pins i)) := h

omit dv fv in
theorem pins_code (a : Calc n s o) (b : Calc n s p) (x : Calc n s e)
    (t : Calc n s prob) :
    Calc n s (fun i => fixSides (o i) (p i) (e i).1 (e i).2 (prob i).1 (prob i).2) := by
  have first := Calc.ifThen t.snd.use t.fst a
  have last := Calc.ifThen t.snd.use a t.fst
  exact (x.fst.cons (x.snd.cons first.singleton)).pair
    ((b.cons last.singleton).pair (x.fst.pair b))

theorem conflict_code (h : Calc n s pins) :
    Ready n s (fun i => (pins i).conflict) := by
  have z := show_pins h
  exact z.fst.any (fun i x => decide (x ∈ (pins i).lo))
    (fun x t => x.member (z.snd.fst.pull Visit.i t))

theorem point_code (h : Calc n s pins) : Apply n s (fun i => (pins i).point) := by
  intro J y k v ctx a
  have m := show_pins (h.pull k ctx)
  exact (Calc.ifThen (a.member m.fst) m.snd.snd.fst
    (Calc.ifThen (a.member m.snd.fst) m.snd.snd.snd a)).same
      (fun j => by simp only [Pins.point,decide_eq_true_eq];rfl)

theorem side_code (pool : Pool n s vs) (cost : Apply n s z) (h : Calc n s pins) :
    Apply n s (fun i => (pins i).side (vs i) (z i)) := by
  have q : CutInput n s vs (fun i => Network.complete (vs i))
      (fun i => (pins i).contracted) z :=
    ⟨pool,pool.graph.data,fun ⦃_ _⦄ k _ ctx a =>
      ((point_code (h.pull k ctx)).atArg a.fst).pair ((point_code (h.pull k ctx)).atArg a.snd),cost⟩
  have m := show_pins h
  have choose := q.cut m.snd.snd.fst m.snd.snd.snd
  have f := pool.lookup choose (h.code.const false).calc
  intro J t k x ctx v
  exact (f.pull k ctx).atArg ((point_code (h.pull k ctx)).atArg v)

omit dv fv in
theorem cut_code (pool : Pool n s vs) (cost : Apply n s z) {u : ∀ i, Side (V i)}
    (on : Apply n s u) : Ready n s (fun i => cut (vs i) (z i) (u i)) := by
  apply pool.graph.data.sumOn (f:=fun i t => emit (u i) t (z i t))
  intro J t k x ctx v
  have lookup := on.pull k ctx
  have yes := ((lookup.atArg v.fst).use.and (lookup.atArg v.snd).use.not)
  exact (yes.ite (cost k x ctx v).use (ctx.const 0)).calc

theorem costs_code (pool : Pool n s vs) (cost : Apply n s z) (limit : Apply n s r)
    (a : Calc n s o) (b : Calc n s p) (x : Calc n s e) :
    Ready n s (fun i => costs (vs i) (o i) (p i) (e i).1 (e i).2 (z i) (r i)) := by
  have both : Calc n s (fun i => allProbes (vs i)) :=
    pool.data.flatMap (fun _ v => [(v,true),(v,false)]) (fun v ctx =>
      (v.pair (ctx.const true).calc).cons (v.pair (ctx.const false).calc).singleton)
  have eligible := both.filter (fun i => usable (o i) (p i) (e i).1 (e i).2)
    (fun w ctx => (conflict_code (pins_code (a.pull Visit.i ctx) (b.pull Visit.i ctx)
      (x.pull Visit.i ctx) w)).not)
  apply Calc.use
  apply eligible.map (fun i => slack (vs i) (o i) (p i) (e i).1 (e i).2 (z i) (r i))
  intro y w ctx
  have g := pool.pull Visit.i ctx
  have rates := cost.pull Visit.i ctx
  have u := pins_code (a.pull Visit.i ctx) (b.pull Visit.i ctx) (x.pull Visit.i ctx) w
  have c := cut_code g rates (side_code g rates u)
  exact (c.ratSub ((limit.pull Visit.i ctx).atArg w.fst).use).calc

theorem delta_code (pool : Pool n s vs) (cost : Apply n s z) (limit : Apply n s r)
    (a : Calc n s o) (b : Calc n s p) (x : Calc n s e) :
    Ready n s (fun i => delta (vs i) (o i) (r i) (p i) (z i) (e i)) := by
  have c := costs_code pool cost limit a b x
  have l := cost.atArg (x.fst.pair b)
  have g := cost.atArg (b.pair x.snd)
  have best := (g.cons c.calc).cheapest l (c:=fun _ => id) (fun ⦃_ _⦄ _ _ _ w => w)
  have k := (x.fst.eq b).or (x.snd.eq b)
  exact (k.ite (c.const 0) best.use).same
    (fun i => by simp only [delta,Bool.or_eq_true,decide_eq_true_eq])

theorem patch_code {u : I → Rat} (cost : Apply n s z) (b : Calc n s p) (x : Calc n s e)
    (amt : Ready n s u) : Apply n s (fun i => patch (z i) (p i) (e i) (u i)) := by
  intro J y t v ctx w
  have left := ((x.fst.pair b).pull t ctx).eq w
  have right := ((b.pair x.snd).pull t ctx).eq w
  have both := (x.pull t ctx).eq w
  have q := amt.pull t ctx
  have d := (cost t v ctx w).use
  exact (((d.ratAdd (both.ite q (ctx.const 0))).ratAdd
    (left.ite q.ratNeg (ctx.const 0))).ratAdd (right.ite q.ratNeg (ctx.const 0))).calc.same
      (fun j => by simp only [patch,changeAt,decide_eq_true_eq])

end Offline2087.Split
