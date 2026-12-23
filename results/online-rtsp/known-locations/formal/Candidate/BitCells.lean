import Candidate.StageList
namespace OnlineRTSP.Bit
open Stack Network Geo
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool : ∀ i, List (V i)} {se : ∀ i, List (Ball (V i))}
    {d : ∀ i, Space (V i)} {o x y : ∀ i, V i} {u v : ∀ i, Ball (V i)}
    {g : ∀ i, Graph (V i)} {a b : ∀ i, Stage (V i)} {T delta : I → Rat}


theorem Ground.house (h : Ground n s d pool se) (t : Scan n s se a) (v : Calc n s x) :
    Calc n s (fun i => Geo.house (d i) (se i) (a i) (x i)) := by
  have found := h.seeds.find (fun i p => decide ((d i).d p.1 (x i) ≤ (a i).rad p)) (by
    intro z pos ctx
    have r := ((t.pull Visit.i ctx).index pos (fun j => j.mem)).1
    exact ((h.metric.pull Visit.i ctx).dist pos.fst (v.pull Visit.i ctx)).ratLe r)
  unfold Geo.house
  apply found.option (fun i o => o.map (a i).rep)
  · exact PT.const v.input .tip
  · intro J z p u e ctx data
    exact ((t.pull p ctx).index data (fun j => List.mem_of_find?_eq_some (e j))).2.some

theorem Ground.center (h : Ground n s d pool se) (t : Scan n s se a) (root : Calc n s o)
    (b : Calc n s u) : Calc n s (fun i => Geo.center (d i) (se i) (a i) (o i) (u i)) :=
  (Calc.ifThen ((h.house t root).eq b.some) root b.fst).same (fun i => by simp [Geo.center])

theorem Ground.project (h : Ground n s d pool se) (t : Scan n s se a) (root : Calc n s o)
    (v : Calc n s x) : Calc n s (fun i => Geo.project (d i) (se i) (a i) (o i) (x i)) := by
  have b := h.house t v
  unfold Geo.project
  apply Calc.getD _ v
  apply b.option (fun i a' => a'.map (Geo.center (d i) (se i) (a i) (o i)))
  · exact PT.const v.input .tip
  · intro J z p _ _ ctx item
    exact ((h.pull p ctx).center (t.pull p ctx) (root.pull p ctx) item).some

theorem Ground.cell (h : Ground n s d pool se) (t : Scan n s se a) (q : Calc n s u) :
    Calc n s (fun i => Geo.cell (d i) (pool i) (se i) (a i) (u i)) := by
  unfold Geo.cell
  apply h.vertices.data.filter
  intro z pos ctx
  exact ((h.pull Visit.i ctx).house (t.pull Visit.i ctx) pos).eq (q.some.pull Visit.i ctx)

theorem Ground.same (h : Ground n s d pool se) (t : Scan n s se a)
    (u : Calc n s x) (v : Calc n s y) :
    Ready n s (fun i => sameCell (d i) (se i) (a i) (x i) (y i)) := by
  have left := h.house t u
  exact left.isSome.and (left.eq (h.house t v))

theorem Ground.labels (h : Ground n s d pool se) (t : Scan n s se a) :
    Calc n s (fun i => labelList (se i) (a i)) := by
  unfold labelList
  apply h.seeds.filter
  intro z p ctx
  exact ((t.pull Visit.i ctx).index p (fun j => j.mem)).2.eq p

theorem Ground.spine (h : Ground n s d pool se) (t : Scan n s se a) (root : Calc n s o) :
    Calc n s (fun i => backbone (d i) (pool i) (se i) (a i) (o i)) := by
  unfold backbone;apply h.vertices.data.filter
  intro z p ctx
  exact ((h.pull Visit.i ctx).project (t.pull Visit.i ctx) (root.pull Visit.i ctx) p).eq p

theorem Ground.contacts (h : Ground n s d pool se) (t : Scan n s se a)
    (w : Scan n s se b) (root : Calc n s o) (pos : Calc n s u) :
    Calc n s (fun i => Geo.contacts (d i) (pool i) (se i) (a i) (b i) (o i) (u i)) := by
  unfold Geo.contacts;apply (h.cell w pos).filter
  intro z p ctx
  exact ((h.pull Visit.i ctx).project (t.pull Visit.i ctx) (root.pull Visit.i ctx) p).eq p

theorem Ground.together (h : Ground n s d pool se) (t : Scan n s se a)
    (u : Calc n s x) (v : Calc n s y) :
    Ready n s (fun i => joint (d i) (se i) (a i) (x i) (y i)) := by
  unfold joint
  apply h.seeds.any
  intro z p ctx
  have r := h.pull Visit.i ctx
  have w := t.pull Visit.i ctx
  have left := w.index p (fun j => j.mem)
  have hit := (r.metric.dist p.fst (u.pull Visit.i ctx)).ratLe left.1
  apply r.seeds.any
  intro z' q e
  have endAt := (v.pull Visit.i ctx).pull Visit.i e
  have right := (w.pull Visit.i e).index q (fun j => j.mem)
  have near := ((r.metric.pull Visit.i e).dist q.fst endAt).ratLe right.1
  exact ((hit.pull Visit.i e).and near).and ((left.2.pull Visit.i e).eq right.2)

end OnlineRTSP.Bit
