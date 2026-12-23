import StaticCore.FlowScale
import StaticCore.FiniteFlow
namespace OnlineRTSP.Bit
open Stack Stored Flow Network Join
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [ce : ∀ i, Codec (E i)]
    [dv : ∀ i, DecidableEq (V i)] 
    [fv : ∀ i, Faithful (V i)] 
    {vs : ∀ i, List (V i)} {l : ∀ i, List (E i)}
    {p : ∀ i, Instance (V i) (E i)} {w : ∀ i, E i → Nat}
    {f : ∀ i, Current (E i)} {m : ∀ i, Frontier (V i) (E i)}
    {a b : ∀ i, V i} {j : ∀ i, E i}

variable {x : ∀ i, E i → Rat}

structure CutInput (n : I → Nat) (s : I → Expr) (vs : ∀ i, List (V i)) (l : ∀ i, List (E i))
    (p : ∀ i, Instance (V i) (E i)) (x : ∀ i, E i → Rat) : Prop where
  vert : Pool n s vs
  edges : Calc n s l
  ends : Apply n s (fun i => (p i).ends)
  rates : Apply n s x

omit dv fv in
theorem CutInput.pull (g : CutInput n s vs l p x) (v : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (v j)) z (fun j => s (v j))) :
    CutInput (fun j => n (v j)) z (fun j => vs (v j)) (fun j => l (v j))
      (fun j => p (v j)) (fun j => x (v j)) :=
  ⟨g.vert.pull v ctx,g.edges.pull v ctx,g.ends.pull v ctx,g.rates.pull v ctx⟩

omit dv fv in
theorem CutInput.integral (g : CutInput n s vs l p x) :
    Atlas n s vs (fun i => names (l i)) (fun i => Flow.reindex (p i) (l i))
      (fun i => scaled (names (l i)) (indexWeights (l i) (x i))) := by
  have t : Apply n s (fun i => indexWeights (l i) (x i)) := by
    intro J z v a ctx q
    exact g.rates v (fun j => (l (v j)).get (a j)) ctx ((g.edges.pull v ctx).finGet q)
  refine ⟨g.vert,g.edges.names,?_,g.edges.names.data.scaled t⟩
  intro J z v a ctx q
  exact g.ends v (fun j => (l (v j)).get (a j)) ctx ((g.edges.pull v ctx).finGet q)

theorem CutInput.cut (g : CutInput n s vs l p x) (ha : Calc n s a) (hb : Calc n s b) :
    Calc n s (fun i => save (vs i) (Stored.mincut (vs i) (l i) (p i) (x i) (a i) (b i))) := by
  apply (g.integral.maxCut ha hb).same
  intro i;rw [Stored.mincut_eq (vs i) _ _ (g.vert.full i)];rfl

omit dv fv in
theorem CutInput.cost (g : CutInput n s vs l p x)
    {mask : ∀ i, Mask (V i)} (u : Apply n s mask) :
    Ready n s (fun i => Cut.cost (p i) (l i) (x i) (mask i)) := by
  apply g.edges.sumOn
  intro J z v a ctx q
  have e := g.ends v a ctx q
  have t := u.pull v ctx
  have cross := (t.atArg e.fst).use.xor (t.atArg e.snd).use
  exact (cross.ite (g.rates v a ctx q).use (ctx.const 0)).calc

theorem CutInput.costOf (g : CutInput n s vs l p x) (ha : Calc n s a) (hb : Calc n s b) :
    Ready n s (fun i => Cut.cost (p i) (l i) (x i)
      (Stored.mincut (vs i) (l i) (p i) (x i) (a i) (b i))) :=
  g.cost (g.vert.lookup (g.cut ha hb) (ha.code.const false).calc)
end OnlineRTSP.Bit
