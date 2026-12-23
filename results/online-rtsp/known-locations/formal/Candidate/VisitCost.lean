import Candidate.VisitState
namespace OnlineRTSP.Bit
open Stack Network Drive
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {d : ∀ i, Space (V i)} {r : ∀ i, V i → Rat} {f : ∀ i, Drive.Stops (V i)}
    {q : ∀ i, Drive.ScanState (V i)} {budget : I → Nat} {time : I → Rat}


omit dv fv in
theorem Calc.finishLog (input : Calc n s q) (root : Calc n s o)
    (metric : Apply n s (fun i => fare (d i)))
    (plans : Apply n s (fun i => station (f i) (r i))) :
    Calc n s (fun i => Drive.finishLog (d i) (o i) (f i) (r i) (q i)) := by
  have b := input.snd.fst
  have entries := input.snd.snd
  have poses := entries.map (fun _ => observations) (fun v _ => v.fst.pair v.snd.snd)
  have l := entries.flatMap (fun i => Drive.lineOf (f i) (r i)) (by
    intro z y ctx
    have drive := y.snd.fst.pair (y.fst.pair (ctx.const false).calc)
    have p := (plans.pull Visit.i ctx).atArg (y.fst.pair y.snd.snd)
    exact drive.cons p.snd)
  have back := b.pair (root.pair (b.code.const false).calc)
  have at0 := b.use.ratAdd (metric.atArg (input.fst.pair root)).use
  exact at0.calc.pair ((l.append back.singleton).pair poses)

omit dv fv in
theorem Pool.itinerary (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (plans : Apply n s (fun i => station (f i) (r i)))
    (w : Bounded n budget) (safe : ∀ i, Growth (d i) (f i) (r i) (budget i))
    (root : Calc n s o) (start : Calc n s x) (clock : Ready n s time) (line : Calc n s l) :
    Calc n s (fun i => Drive.travel (d i) (o i) (f i) (r i) (x i) (time i) (l i)) := by
  have u := base.accumulate metric plans w safe start clock line
  exact (u.finishLog root metric plans).same (fun _ => by_visits ..)

omit dv fv in
theorem Pool.edgeBits (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i))) :
    ∃ b, Bounded n b ∧ ∀ i x y, OnlineRTSP.width ((d i).d x y) ≤ b i := by
  have inputs := base.graph.data.save metric
  refine ⟨_,inputs.bound,fun i x y => ?_⟩
  have v := saved_at (l:=Network.complete (pool i)) (i:=(x,y)) (fare (d i)) (base.graph.full i (x,y))
  exact Nat.le_trans (rwidth (fare (d i) (x,y))).1 v

omit dv fv in
theorem Pool.withCosts (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (plans : Apply n s (fun i => station (f i) (r i)))
    (w : Bounded n budget) (safe : ∀ i x t, OnlineRTSP.width (f i (r i) x t).1 ≤ budget i)
    (root : Calc n s o) (start : Calc n s x) (clock : Ready n s time) (line : Calc n s l) :
    Calc n s (fun i => Drive.travel (d i) (o i) (f i) (r i) (x i) (time i) (l i)) := by
  obtain ⟨b,lim,edge⟩ := base.edgeBits metric
  apply base.itinerary metric plans ((lim.plus w).plus (Bounded.const n 2)) _ root start clock line
  intro i x y t
  have z := edge i x y
  have := width_add t ((d i).d x y)
  have := safe i y (t+(d i).d x y)
  have := width_add (t+(d i).d x y) (f i (r i) y (t+(d i).d x y)).1
  constructor <;> omega

end OnlineRTSP.Bit
