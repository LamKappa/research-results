import Candidate.SparseSet
namespace OnlineRTSP.Bit
open Stack Network Geo

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs l roots : ∀ i, List (V i)}
    {a b : ∀ i, V i} {e : ∀ i, Edge (V i)}
    {d : ∀ i, Space (V i)} {w : ∀ i, Edge (V i) → Rat} {g : ∀ i, Graph (V i)}
    {selections : ∀ i, List (Ball (V i))} {seed : ∀ i, Ball (V i)} {L : I → Rat}


omit dv fv in
theorem Apply.dist (metric : Apply n s (fun i => Network.fare (d i)))
    (x : Calc n s a) (y : Calc n s b) :
    Ready n s (fun i => (d i).d (a i) (b i)) :=
  (metric.atArg (x.pair y)).use

omit dv fv in
theorem Calc.diameter (points : Calc n s l) (metric : Apply n s (fun i => fare (d i))) :
    Ready n s (fun i => Geo.diameter (d i) (l i)) := by
  apply ((points.graph.vector metric).use.peak).same
  intro i
  rw [List.foldl_reverse];rfl

theorem Pool.treeCharge (pool : Pool n s vs) (input : Calc n s l)
    (root : Calc n s a) (metric : Apply n s (fun i => fare (d i))) :
    Ready n s (fun i => treeCost (d i) (l i) (a i)) :=
  (pool.spanning input root metric).sumOn metric

omit dv fv in
theorem Calc.region (points : Calc n s l) (z : Calc n s seed)
    (metric : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => Geo.region (d i) (seed i) (l i)) := by
  unfold Geo.region
  apply points.filter
  intro q u ctx
  have b := z.pull Visit.i ctx
  exact ((metric.pull Visit.i ctx).dist b.fst u).ratLe b.snd.use

theorem Pool.candidates (pool : Pool n s vs) (rate : Ready n s L)
    (metric : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => choices (d i) (vs i) (L i)) := by
  have balls : Calc n s (fun i => allBalls (d i) (vs i)) := by
    unfold allBalls
    apply pool.data.flatMap
    intro z x ctx
    have q := metric.pull Visit.i ctx
    apply (pool.graph.data.pull Visit.i ctx).map
    exact fun v p => (x.pull Visit.i p).pair ((q.pull Visit.i p).atArg v)
  unfold choices;apply balls.filter
  intro z v ctx
  have q := metric.pull Visit.i ctx
  have data := pool.pull Visit.i ctx
  have subset := data.data.region v q
  have cost := data.treeCharge subset v.fst q
  have r := v.snd.use
  exact ((r.const 0).ratLt r).and (((rate.pull Visit.i ctx).ratMul r).ratLt cost)

omit dv fv in
theorem Calc.chooseBall (items : Calc n s selections)
    (metric : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => Geo.chooseBall (d i) (selections i)) := by
  apply items.listCases (fun i => Geo.chooseBall (d i))
  · exact PT.const items.input .tip
  · intro J z p x l _ ctx u v
    have cmp : Apply (fun j => n (p j)) z (fun j (b : Ball (V (p j))) => -b.2) := by
      intro K z' _ _ _ w
      exact w.snd.use.ratNeg.calc
    have b := v.cheapest u cmp
    have rest := (u.cons v).filter (fun j => apart (d (p j)) (heaviest (x j) (l j))) (by
      intro z' w c
      have lead := b.pull Visit.i c
      have d := ((metric.pull p ctx).pull Visit.i c).dist lead.fst w.fst
      exact ((d.const 2).ratMul (lead.snd.use.ratAdd w.snd.use)).ratLt d)
    exact (b.pair rest).some

theorem greedy_safe {Z : Type} [Codec Z] (d : Space Z) (initial : List (Ball Z)) :
    SafeList (Geo.chooseBall d) (fun q => q.Sublist initial) (width initial) := by
  constructor
  intro x a y safe hit
  cases x with
  | nil => contradiction
  | cons b l =>
    rw [Geo.chooseBall] at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact ⟨List.filter_sublist.trans safe,width_mem (safe.subset (heaviest_mem ..))⟩

omit dv fv in
theorem Calc.picked (items : Calc n s selections)
    (metric : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => Geo.picked (d i) (selections i)) := by
  unfold Geo.picked choose
  apply items.asDisplay.num.collect (fun _ => id) (fun i v => v.Sublist (selections i))
    items (fun _ => List.Sublist.refl _) items.bound items.bound
    (fun _ _ v => sub_width v) (fun _ => greedy_safe ..)
  intro J z p x _ ctx t
  have list : Calc _ z x := t
  exact (list.chooseBall (metric.pull p ctx)).same (fun j => by
    cases Geo.chooseBall (d (p j)) (x j) <;> rfl)

theorem Pool.seeds (pool : Pool n s vs) (rate : Ready n s L)
    (metric : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => Geo.seeds (d i) (vs i) (L i)) :=
  (pool.candidates rate metric).picked metric
end OnlineRTSP.Bit
