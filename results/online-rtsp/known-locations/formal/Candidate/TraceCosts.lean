import Candidate.TraceStorage
namespace OnlineRTSP.Bit
open Stack Network Branch
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Trail (V i)} {idx : I → Nat}

variable {state : ∀ i, Branch.State (V i)}

theorem Calc.enter (r : Calc n s u) (x : Calc n s e) :
    Ready n s (fun i => entering (u i) (e i)) :=
  ((x.fst.member r).not.and (x.snd.member r)).same (fun _ => by simp [entering])

theorem Calc.reprice (h : Calc n s trail) (cost : Apply n s w) :
    Apply n s (fun i => residual (w i) (trail i)) := by
  intro J z p x ctx v
  have fee : Ready (fun j => n (p j)) z (fun j => OnlineRTSP.sumOn (trail (p j)) (taken (x j))) := by
    apply (h.pull p ctx).sumOn
    intro W y k _ t a
    have hit := a.fst.enter (v.pull k t)
    exact (hit.ite a.snd.snd.use (t.const 0)).calc
  exact ((cost p x ctx v).use.ratSub fee).calc

omit dv fv in
theorem Calc.freeEdges (h : Calc n s vs) (cost : Apply n s w) :
    Calc n s (fun i => freeArcs (vs i) (w i)) := by
  apply h.graph.filter
  intro z e ctx
  exact (cost Visit.i (fun j => j.a) ctx e).use.ratEq (ctx.const 0)

theorem Calc.arcFee (h : Calc n s vs) (part : Calc n s u) (root : Calc n s o)
    (cost : Apply n s w) : Ready n s (fun i => price (vs i) (u i) (o i) (w i)) := by
  have q := h.graph.filter (fun i => entering (u i))
    (fun v ctx => (part.pull Visit.i ctx).enter v)
  exact (cost.atArg (q.cheapest (q.headD (root.pair root)) cost)).use

theorem Pool.collectFee (base : Pool n s pool) (data : Calc n s vs)
    (r : Calc n s roots) (root : Calc n s o) (prior : Calc n s (fun i => (state i).2))
    (cost : Apply n s (fun i => (state i).1)) :
    Calc n s (fun i => (single (vs i) (roots i) (o i) (state i)).2) := by
  have graph := data.freeEdges cost
  have fee := base.sourcePart data graph r root
  have value := data.arcFee fee root cost
  have item := fee.pair (graph.pair value.calc)
  have skip := (base.dark data graph r).empty
  exact (Calc.ifThen skip prior (item.cons prior)).same (fun i => by unfold single;dsimp only;split <;> rfl)

theorem Calc.costAt {k : I → Nat} (cost : Apply n s w)
    (loc : ∀ i, roots i ⊆ vs i) (m : ∀ i, o i ∈ roots i) (pos : ∀ i, Nonnegative (vs i) (w i))
    (tr : Calc n s (fun i => (Branch.reduce (vs i) (roots i) (o i) (w i) (k i)).2)) :
    Apply n s (fun i => (Branch.reduce (vs i) (roots i) (o i) (w i) (k i)).1) := by
  have eq := funext (fun i => (Branch.storage (loc i) (m i) (pos i) (k i)).exactData)
  rw [eq];exact tr.reprice cost

end OnlineRTSP.Bit
