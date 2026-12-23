import Candidate.UnusedEdges
namespace OnlineRTSP.Bit
open Stack Network Excursion
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}

theorem Pool.correction (base : Pool n s pool) (vertices : Calc n s vs)
    (root : Calc n s o) (links : Calc n s fixes) (metric : Apply n s (fun i => fare (d i)))
    (graph : Calc n s g) :
    Calc n s (fun i => Excursion.repair (d i) (pool i) (vs i) (o i) (fixes i) (g i)) := by
  have tree := base.spanning links root metric
  have match0 := base.repair vertices root metric graph
  exact (graph.append match0).append (tree.append tree)

theorem Calc.workNow (late : Apply n s pending) (road : Calc n s marks) (v : Calc n s x) :
    Ready n s (fun i => Excursion.now (pending i) (marks i) (x i)) :=
  (late.atArg v).use.not.and (v.member road)

theorem Calc.cleanUp (jobs : Calc n s need) (late : Apply n s pending) (paths : Calc n s rides) :
    Calc n s (fun i => Excursion.cleanUp (need i) (pending i) (rides i)) := by
  let f := fun i => Excursion.now (pending i) (rides i).1
  have served := jobs.filter f
    (fun v ctx => Calc.workNow (late.pull Visit.i ctx) (paths.fst.pull Visit.i ctx) v)
  have keep := jobs.filter (fun i x => !(f i x))
    (fun v ctx => (Calc.workNow (late.pull Visit.i ctx) (paths.fst.pull Visit.i ctx) v).not)
  exact (served.record paths.fst).pair (keep.record paths.snd)

theorem Calc.siteRoom (v : Calc n s vs) (jobs : Calc n s need) (links : Calc n s fixes) :
    Calc n s (fun i => Excursion.room (vs i) (need i) (fixes i)) := by
  apply v.filter
  intro z x ctx
  exact (x.member (jobs.pull Visit.i ctx)).or (x.member (links.pull Visit.i ctx))

omit dv fv in
theorem Calc.demands (jobs : Calc n s need) (links : Calc n s fixes) (late : Apply n s pending) :
    Calc n s (fun i => Excursion.demand (need i) (fixes i) (pending i)) :=
  (jobs.filter pending (fun v ctx => (late Visit.i (fun j => j.a) ctx v).use)).append links

theorem Pool.sortie (base : Pool n s pool) (vertices : Calc n s vs) (jobs : Calc n s need)
    (root : Calc n s o) (links : Calc n s fixes) (road : Calc n s marks)
    (metric : Apply n s (fun i => fare (d i))) (late : Apply n s pending)
    (ready : ∀ i, Prepared (vs i) (need i) (fixes i) (marks i) (o i)) :
    Calc n s (fun i => Excursion.sortie (d i) (pool i) (vs i) (need i) (fixes i) (marks i)
      (o i) (pending i)) := by
  have graph := base.both (vertices.siteRoom jobs links) (road.append links) links
    (jobs.demands links late) root metric (fun i => (ready i).requirements _)
      (fun i _ _ => (d i).pos ..)
  have correction := base.correction vertices root links metric graph
  exact jobs.cleanUp late (base.roundTrips correction root road)

omit dv fv in
theorem Pool.outlay {B : I → Rat} (base : Pool n s pool) (root : Calc n s o)
    (metric : Apply n s (fun i => fare (d i))) (amount : Ready n s B) (paths : Calc n s rides) :
    Ready n s (fun i => Excursion.outlay (d i) (o i) (B i) (rides i)) :=
  ((amount.const 0).ratMax ((base.via root root paths.fst metric).ratSub amount)).ratAdd
    (base.via root root paths.snd metric)

end OnlineRTSP.Bit
