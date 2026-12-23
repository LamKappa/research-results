import StaticCore.BitCollect
namespace OnlineRTSP.Bit
open Stack Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs l roots : ∀ i, List (V i)}
    {a b : ∀ i, V i} {e : ∀ i, Edge (V i)}
    {d : ∀ i, Space (V i)} {w : ∀ i, Edge (V i) → Rat} {g : ∀ i, Graph (V i)}

variable {c : ∀ i, Marking (V i)}

omit dv fv in
theorem Calc.graph (h : Calc n s l) :
    Calc n s (fun i => Network.complete (l i)) := by
  unfold Network.complete
  apply h.flatMap
  intro z first ctx
  apply (h.pull Visit.i ctx).map
  intro z' second q
  exact (first.pull Visit.i q).pair second

omit dv fv in
theorem Pool.graph (h : Pool n s vs) : Pool n s (fun i => Network.complete (vs i)) :=
  ⟨h.data.graph,fun i _ => in_complete.mpr ⟨h.full i _,h.full i _⟩⟩

omit dv fv in
theorem Calc.minEdge (h : Calc n s g) (u : Apply n s w) :
    Calc n s (fun i => cheapestEdge (w i) (g i)) := by
  apply h.listCases (fun i => cheapestEdge (w i))
  · exact PT.const h.input .tip
  · intro J z p x l _ ctx base rest
    exact (rest.cheapest base (u.pull p ctx)).some

def marking {V : Type} (pool : List V) (m : Marking V) :=
  (Stored.save pool m.label,m.free)

theorem Pool.label (h : Pool n s vs) (root : Calc n s a)
    (t : Calc n s (fun i => marking (vs i) (c i))) :
    Apply n s (fun i => (c i).label) :=
  h.lookup t.fst root

theorem Pool.labels (h : Pool n s vs) (data : Calc n s l) (start : Calc n s roots)
    (root : Calc n s a) :
    Calc n s (fun i => marking (vs i) (startLabels (l i) (roots i) (a i))) := by
  have tag : Apply n s (fun i => (startLabels (l i) (roots i) (a i)).label) := by
    intro J z p y ctx t
    exact (Calc.ifThen (t.member (start.pull p ctx)) (root.pull p ctx) t).same
      (fun j => by simp [startLabels])
  have active := data.filter (fun i v => decide (v ∉ roots i)) (fun v ctx =>
    (v.member (start.pull Visit.i ctx)).not.same (fun j => by
      apply Bool.eq_iff_iff.mpr;simp))
  exact (h.data.save tag).pair active

theorem Pool.menu (h : Pool n s vs) (data : Calc n s l)
    (root : Calc n s a) (t : Calc n s (fun i => marking (vs i) (c i))) :
    Calc n s (fun i => Network.menu (l i) (c i)) := by
  unfold Network.menu;apply data.graph.filter
  intro z v ctx
  have tag := (h.label root t).pull Visit.i ctx
  exact ((tag.atArg v.fst).eq (tag.atArg v.snd)).not.same (fun j => by
    apply Bool.eq_iff_iff.mpr;simp)

theorem Pool.link (h : Pool n s vs)
    (root : Calc n s a) (t : Calc n s (fun i => marking (vs i) (c i))) (u : Calc n s e) :
    Calc n s (fun i => marking (vs i) (Network.link (a i) (c i) (e i))) := by
  have tag := h.label root t
  have x := tag.atArg u.fst
  have y := tag.atArg u.snd
  have high := x.eq root
  have lost : Calc n s (fun i => lose (a i) (c i) (e i)) :=
    (Calc.ifThen high y x).same (fun j => by simp [lose])
  have kept : Calc n s (fun i => Network.keep (a i) (c i) (e i)) :=
    (Calc.ifThen high x y).same (fun j => by simp [Network.keep])
  have tag' : Apply n s (fun i => (Network.link (a i) (c i) (e i)).label) := by
    intro J z p a ctx r
    have b := tag p a ctx r
    exact (Calc.ifThen (b.eq (lost.pull p ctx)) (kept.pull p ctx) b).same
      (fun j => by simp [Network.link])
  exact (h.data.save tag').pair (t.snd.erase lost)

end OnlineRTSP.Bit
