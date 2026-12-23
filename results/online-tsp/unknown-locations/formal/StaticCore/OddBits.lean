import StaticCore.BitMasks
namespace OnlineRTSP.Bit
open Stack Network Join Cut
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [ce : ∀ i, Codec (E i)]
    [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs : ∀ i, List (V i)} {l : ∀ i, List (E i)}
    {p : ∀ i, Instance (V i) (E i)} {x : ∀ i, E i → Rat}
    {a b : ∀ i, V i} {t : ∀ i, List (V i)}


theorem CutInput.pivot (h : CutInput n s vs l p x) (u : Calc n s a) (v : Calc n s b)
    (r : Calc n s t) :
    Calc n s (fun i => Cut.pivot (Cut.cost (p i) (l i) (x i))
      (Stored.mincut (vs i) (l i) (p i) (x i)) (a i) (b i) (t i)) := by
  unfold Cut.pivot
  apply r.cheapest v
  intro J z j y ctx w
  exact ((h.pull j ctx).costOf (u.pull j ctx) w).calc

theorem CutInput.sides (h : CutInput n s vs l p x) (u : Calc n s a) (v : Calc n s b) :
    Apply n s (fun i => Stored.mincut (vs i) (l i) (p i) (x i) (a i) (b i)) :=
  h.vert.lookup (h.cut u v) (u.code.const false).calc

theorem CutInput.expand (h : CutInput n s vs l p x) :
    Apply n s (fun i => children (Cut.cost (p i) (l i) (x i))
      (Stored.mincut (vs i) (l i) (p i) (x i))) := by
  intro J z j t ctx nodes
  have g := h.pull j ctx
  apply nodes.twoCases (fun i => children (Cut.cost (p (j i)) (l (j i)) (x (j i)))
      (Stored.mincut (vs (j i)) (l (j i)) (p (j i)) (x (j i))))
  · exact PT.const nodes.input .tip
  · intro _ _;rfl
  · intro K y q a b l' _ e u v rem
    have g' := g.pull q e
    have i := g'.pivot u v rem
    have mask := g'.sides u i
    have whole := u.cons (v.cons rem)
    exact (whole.masked mask).cons (whole.masked (flip_mask mask)).singleton

theorem CutInput.step (h : CutInput n s vs l p x)
    {lookup : ∀ i, List (V i) → CutCode (V i)} (table : Apply n s lookup) :
    Apply n s (fun i => cutStep (vs i) (Cut.cost (p i) (l i) (x i))
      (Stored.mincut (vs i) (l i) (p i) (x i)) (lookup i)) := by
  intro J z j t ctx nodes
  have g := h.pull j ctx
  apply nodes.twoCases (fun i => cutStep (vs (j i)) (Cut.cost (p (j i)) (l (j i)) (x (j i)))
      (Stored.mincut (vs (j i)) (l (j i)) (p (j i)) (x (j i))) (lookup (j i)))
  · exact PT.const nodes.input .tip
  · intro _ _;rfl
  · intro K y q a b l' _ e u v rem
    have g' := g.pull q e
    have i := g'.pivot u v rem
    have mask := g'.sides u i
    have whole := u.cons (v.cons rem)
    have sub := (table.pull j ctx).pull q e
    have low := g'.vert.bothSides mask u i sub whole
    have high := (g'.cut u i).some
    have cost := g'.cost mask
    have fail : Calc (fun h => n (j (q h))) y (fun h => (none : CutCode (V (j (q h))))) :=
      PT.const u.input .tip
    apply (Calc.ifThen ((cost.const 1).ratLe cost) fail
      (Calc.ifThen (whole.toggle mask) high low)).same
    intro k
    rw [cutStep]
    simp only [decide_eq_true_eq]

theorem CutInput.search (h : CutInput n s vs l p x)
    (nodes : Calc n s t) :
    Calc n s (fun i => cutAnswer (vs i) (Cut.cost (p i) (l i) (x i))
      (Stored.mincut (vs i) (l i) (p i) (x i)) (t i).length (t i)) := by
  have nil : Calc n s (fun i => (none : CutCode (V i))) := PT.const nodes.input .tip
  have sm := (((nodes.bound.plus (Bounded.const _ 1)).times nodes.bound).plus (Bounded.const _ 1))
  have val := (foot h.vert.bound (Bounded.const _ 3)).plus (Bounded.const _ 2)
  refine table_cost (f:=fun i => cutAnswer (vs i) (Cut.cost (p i) (l i) (x i))
      (Stored.mincut (vs i) (l i) (p i) (x i)))
    (step:=fun i => cutStep (vs i) (Cut.cost (p i) (l i) (x i))
      (Stored.mincut (vs i) (l i) (p i) (x i)))
    nodes nodes.asDisplay.num h.expand nil ?_ ?_ (fun i => cut_rule _ _ _ (h.vert.full i))
    sm val (fun _ => cut_bounds ..)
  · intro J z j t ctx _
    exact nil.pull j ctx
  · intro J z j g ctx sub
    exact (h.pull j ctx).step sub

end OnlineRTSP.Bit
