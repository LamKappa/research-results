import Candidate.UndoProgram
namespace OnlineRTSP.Bit
open Stack Network Branch
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Trail (V i)} {idx : I → Nat}


theorem hops_count {U : Type} (l : List U) (w : Edge U → Rat) (x y : U) (n : Nat) :
    (hops l w n x y).length ≤ n+1 := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have z : hops l w (n+1) x y ∈ possibilities l (hops l w n) y := cheapest_mem ..
    rcases List.mem_cons.mp z with e|f
    · rw [e];simp
    · obtain ⟨a,_,eq⟩ := List.mem_map.mp f
      rw [←eq];exact Nat.succ_le_succ (ih a)

omit dv fv in
theorem Pool.flight (base : Pool n s pool) (cost : Apply n s w) (start : Calc n s x) :
    Apply n s (fun i => Branch.flight (w i) (x i)) :=
  fun ⦃_ _⦄ p _ ctx v => (((base.pull p ctx).moves (start.pull p ctx) v).sumOn (cost.pull p ctx)).calc

def hopMap {U : Type} (l : List U) (w : Edge U → Rat) (n : Nat) (p : Edge U) :=
  hops l w n p.1 p.2

omit dv fv in
theorem Pool.nextPaths (base : Pool n s pool) (data : Calc n s vs) (cost : Apply n s w)
    (prev : Apply n s (fun i => hopMap (vs i) (w i) (idx i))) :
    Apply n s (fun i => hopMap (vs i) (w i) (idx i+1)) := by
  intro J z p pair ctx v
  have options := (data.pull p ctx).map
    (fun j a => a::hops (vs (p j)) (w (p j)) (idx (p j)) a (pair j).2) (by
    intro z0 a c
    have t := (prev.pull p ctx).pull Visit.i c
    exact a.cons (t.atArg (a.pair (v.snd.pull Visit.i c))))
  exact options.cheapest v.snd.singleton ((base.pull p ctx).flight (cost.pull p ctx) v.fst)

theorem Pool.links (base : Pool n s pool) (data : Calc n s vs) (cost : Apply n s w) :
    Apply n s (fun i => hopMap (vs i) (w i) (vs i).length) := by
  let stored := fun i k => Stored.save (Network.complete (pool i)) (hopMap (vs i) (w i) k)
  have blank : Calc n s (fun i => ([] : List (V i))) := PT.const data.input .tip
  have seed : Calc n s (fun i => stored i 0) := base.graph.data.save
    (f:=fun i => hopMap (vs i) (w i) 0) (fun ⦃_ _⦄ _ _ _ p => p.snd.singleton)
  have count := data.asDisplay.num
  have cap := foot base.graph.bound (seq_budget base.bound (count.bound.plus (Bounded.const _ 1)))
  have comp : Calc n s (fun i => stored i (vs i).length) := by
    apply count.walk stored seed cap
    · intro i k le
      apply saved_width (Nat.le_refl _)
      intro e _
      apply Nat.le_trans (width_list (fun x _ => width_mem (base.full i x)))
      have len : (hopMap (vs i) (w i) k e).length ≤ (vs i).length+1 :=
        Nat.le_trans (hops_count ..) (Nat.succ_le_succ le)
      exact Nat.add_le_add (Nat.mul_le_mul_left _ len) (Nat.le_refl _)
    · intro J z p k _ ctx _ old
      have b := base.pull p ctx
      have use0 := b.graph.lookup (f:=fun j => hopMap (vs (p j)) (w (p j)) (k j)) old (blank.pull p ctx)
      exact b.graph.data.save (b.nextPaths (data.pull p ctx) (cost.pull p ctx) use0)
  exact base.graph.lookup comp blank

omit dv fv in
theorem Pool.spanCost (base : Pool n s pool) (cost : Apply n s w)
    (paths : Apply n s (fun i => hopMap (vs i) (w i) (vs i).length)) :
    Apply n s (fun i => Branch.spanCost (vs i) (w i)) := by
  intro J z p x ctx v
  exact ((base.pull p ctx).flight (cost.pull p ctx) v.fst).atArg (paths p x ctx v)

omit dv fv in
theorem Pool.expandLinks (base : Pool n s pool)
    (paths : Apply n s (fun i => hopMap (vs i) (w i) (vs i).length)) (graph : Calc n s g) :
    Calc n s (fun i => revertLinks (vs i) (w i) (g i)) := by
  apply graph.flatMap
  intro z v ctx
  exact (base.pull Visit.i ctx).moves v.fst ((paths.pull Visit.i ctx).atArg v)

end OnlineRTSP.Bit
