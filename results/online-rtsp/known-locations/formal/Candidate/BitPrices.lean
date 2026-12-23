import Candidate.WindowTime
namespace OnlineRTSP.Bit
open Stack Polytope Network Join Price
variable {I J : Type} {n : I → Nat} {s : I → Expr} {D : I → Type}
    [cd : ∀ i, Codec (D i)]
    {vs l : ∀ i, List (D i)} {x : ∀ i, Vec (D i)}
    {B K H R Z : I → Nat} {eps : I → Rat} {w : ∀ i, D i → Nat} {u : ∀ i, D i}
    {plane : ∀ i, Plane (D i)} {sep : ∀ i, SelectRule (D i)}

variable [dd : ∀ i, DecidableEq (D i)] [fd : ∀ i, Faithful (D i)]

theorem SelectTime.value (t : SelectTime n s vs sep) (pool : Pool n s vs)
    (d : Calc n s l) (base : Calc n s u) (h : Ready n s B) (k : Ready n s K)
    (cost : Apply n s w) :
    Ready n s (fun i => implicitValue (vs i) (u i) (l i) (B i) (K i) (sep i) (w i)) := by
  have D := d.asDisplay.num.gridBound k
  have H := (d.total cost).mul h
  have test := t.binary pool d base h k D cost
  have num := (D.grid.mul H).binaryMin test
  exact D.restore H num

omit dd fd in
theorem Pool.cutPlane {mask : ∀ i, Mask (D i)}
    (h : Pool n s vs) (z : Apply n s mask) :
    Calc n s (fun i => storePlane (complete (vs i)) (cutRow (mask i))) := by
  have entries : Apply n s (fun i => (cutRow (mask i)).normal) := by
    intro J q p x ctx a
    have m := z.pull p ctx
    have bit := (m.atArg a.fst).eq (m.atArg a.snd)
    exact (bit.ite (ctx.const (0:Int)) (ctx.const (-1:Int))).calc.same
      (fun i => by simp [cutRow])
  exact (h.graph.data.save entries).pair (h.data.code.const (-2:Int)).calc

theorem Pool.cutRule (h : Pool n s vs) (data : Calc n s l) :
    SelectTime n s (fun i => complete (vs i)) (fun i => minCutRule (vs i) (l i)) := by
  intro J z p e x ctx r price
  have keys := data.pull p ctx
  have full := h.pull p ctx
  unfold minCutRule
  apply keys.twoCases (fun j t =>
    (violating t (e j) (x j) (Stored.mincut (vs (p j)) (complete t) (undirected (D (p j))) (x j))).map
    (storePlane (complete (vs (p j)))))
  · exact PT.const ctx.input .tip
  · intro _ _;rfl
  · intro T y q a b tail _ c l1 l2 rest
    let f := fun i => p (q i)
    let vertices := fun i => a i::b i::tail i
    have t := full.pull q c
    have g : CutInput (fun i => n (f i)) y (fun i => vs (f i))
        (fun i => complete (vertices i)) (fun i => undirected (D (f i))) (fun i => x (q i)) :=
      ⟨t,(l1.cons (l2.cons rest)).graph,fun ⦃_ _⦄ _ _ _ v => v,price.pull q c⟩
    have pivot := g.pivot l1 l2 rest
    have sides := g.sides l1 pivot
    have bill := g.cost sides
    have row := (t.cutPlane sides).some
    have limit := (r.const 2).ratSub r
    have test := bill.ratLt (limit.pull q c)
    have nil : Calc (fun i => n (f i)) y
        (fun i => (none : Option (Stored.Table (Edge (D (f i))) Int × Int))) :=
      PT.const c.input .tip
    apply (Calc.ifThen test row nil).same
    intro j
    simp only [f,vertices,violating,decide_eq_true_eq]
    rw [apply_ite (Option.map (storePlane _)),capacity_same];rfl

theorem Pool.price {metric : ∀ i, Space (D i)}
    (h : Pool n s vs) (data : Calc n s l) (c : Apply n s (fun i => fare (metric i))) :
    Ready n s (fun i => mu (vs i) (l i) (metric i)) := by
  apply Calc.use
  apply data.listCases (fun i t => mu (vs i) t (metric i))
  · exact (data.code.const (0:Rat)).calc
  · intro J z p a l _ ctx first rest
    have hp := h.pull p ctx
    have t := first.cons rest
    have cost := c.pull p ctx
    have v := (hp.cutRule t).value hp.graph t.graph (first.pair first)
      (ctx.const 2) (ctx.const 1) (t.graph.scaled cost)
    exact (v.ratDiv (t.graph.common cost).ofNat).calc

end OnlineRTSP.Bit
