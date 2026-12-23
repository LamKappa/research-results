import StaticCore.EdgeSelect
namespace OnlineRTSP.Bit
open Stack Network
variable {U : Type} [DecidableEq U] [Codec U]

def pairStep (g : Graph U) :=
  ((incidence g).find? (fun x => odd x g)).map fun x =>
    let q := Network.chain g.length x g
    ((x,q.1),q.2)

omit [Codec U] in
theorem pairStep_eq (g : Graph U) (k : Nat) :
    (listing pairStep k g).2=pairOff k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [listing,pairStep,pairOff]
    cases (incidence g).find? (fun x => odd x g) with
    | none => rfl
    | some x => exact congrArg (List.cons _) (ih _)

theorem pair_safe {vs : List U} (all : ∀ v, v ∈ vs) (base : Graph U) :
    SafeList pairStep (fun t => t.Sublist base) (2*width vs+1) := by
  constructor
  intro l e g t m
  obtain ⟨x,_,q⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
  exact ⟨(along_shrinks ..).trans t,edge_width all _⟩
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs l roots : ∀ i, List (V i)}
    {a b : ∀ i, V i} {e : ∀ i, Edge (V i)}
    {d : ∀ i, Space (V i)} {w : ∀ i, Edge (V i) → Rat} {g : ∀ i, Graph (V i)}

omit dv fv in
theorem Calc.incidence (h : Calc n s g) : Calc n s (fun i => Network.incidence (g i)) :=
  h.flatMap (fun _ v => [v.1,v.2]) (fun v _ => v.fst.cons v.snd.singleton)

theorem Calc.odd (h : Calc n s g) (p : Calc n s a) :
    Ready n s (fun i => Network.odd (a i) (g i)) :=
  (h.incidence.toggle p.atPoint).same (fun i => by rw [parity_of_incidence,odd_at])

theorem Pool.pairStep (pool : Pool n s vs) (h : Calc n s g) :
    Calc n s (fun i => Bit.pairStep (g i)) := by
  have od := h.incidence.find (fun i v => odd v (g i)) (fun v ctx => (h.pull Visit.i ctx).odd v)
  apply od.option (fun i t => t.map (fun v =>
    ((v,(Network.chain (g i).length v (g i)).1),(Network.chain (g i).length v (g i)).2)))
  · exact PT.const h.input .tip
  · intro J z p v _ ctx u
    have t := (pool.pull p ctx).chain (h.pull p ctx) u
    exact ((u.pair t.fst).pair t.snd).some

theorem Pool.compress (pool : Pool n s vs) (h : Calc n s g) :
    Calc n s (fun i => Network.compress (g i)) := by
  have cap := ((Bounded.const n 2).times pool.bound).plus (Bounded.const n 1)
  have t : Calc n s (fun i => (listing Bit.pairStep (g i).length (g i)).2) := by
    apply h.asDisplay.num.collect (fun _ => id) (fun i t => t.Sublist (g i)) h
      (fun _ => List.Sublist.refl _) cap h.bound (fun _ _ t => sub_width t)
      (fun i => pair_safe (pool.full i) (g i))
    intro J z p v _ ctx input
    exact ((pool.pull p ctx).pairStep (g:=v) input).same (fun i => by
      cases Bit.pairStep (v i) <;> rfl)
  exact t.same (fun _ => pairStep_eq ..)

theorem Pool.repair (pool : Pool n s vs) (vertices : Calc n s l)
    (root : Calc n s a) (metric : Apply n s (fun i => Network.fare (d i))) (h : Calc n s g) :
    Calc n s (fun i => minimumPairs (vs i) (l i) (a i) (d i) (g i)) := by
  let instanceAt := fun i => repairing (g i) (a i) (a i)
  have p : Atlas n s vs (fun i => Network.complete (vs i)) instanceAt
      (fun i => Flow.scaled (Network.complete (l i)) (fare (d i))) :=
    ⟨pool,pool.graph,fun ⦃_ _⦄ _ _ _ w => w,vertices.graph.scaled metric⟩
  have target := h.incidence.append (root.cons root.singleton)
  exact pool.compress (p.cheapest target vertices.graph)

end OnlineRTSP.Bit
