import Candidate.KeyPrograms
namespace OnlineRTSP.Bit
open Stack Route Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}


structure MenuTime (n : I → Nat) (s : I → Expr) (pool : ∀ i, List (V i))
    (P : ∀ i, Rules (V i)) (N M : I → Nat) : Prop where
  ground : Pool n s pool
  length : Apply n s (fun i => fare (P i).space)
  grid : Ready n s (fun i => (P i).grid)
  must : Apply n s (fun i => (P i).required)
  offers : Apply n s (fun i => (P i).menu)
  count : Unary n s N
  cap : Unary n s M

omit dv fv in
theorem MenuTime.pull (h : MenuTime n s pool P N M) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    MenuTime (fun j => n (p j)) z (fun j => pool (p j)) (fun j => P (p j))
      (fun j => N (p j)) (fun j => M (p j)) :=
  ⟨h.ground.pull p ctx,h.length.pull p ctx,h.grid.pull p ctx,h.must.pull p ctx,h.offers.pull p ctx,
    (h.count.reindex p).after ctx,(h.cap.reindex p).after ctx⟩

omit dv fv in
theorem Calc.marks (h : Calc n s p) : Calc n s (fun i => Route.marks (p i)) := by
  unfold Route.marks
  apply (h.snd.fst.cons h.snd.snd).map
  intro z v ctx
  exact (h.fst.pull Visit.i ctx).pair v

omit dv fv in
theorem Calc.placements (h : Calc n s legs) : Calc n s (fun i => Route.placements (legs i)) :=
  h.flatMap (fun _ => Route.marks) (fun p _ => p.marks)

omit dv fv in
theorem Pool.endpoint (h : Pool n s pool) (root : Calc n s a) (path : Calc n s X) :
    Calc n s (fun i => Network.endpoint (a i) (X i)) := by
  apply path.scan (fun i => Network.endpoint (a i)) root
  · apply (h.bound.reindex Visit.i).le
    exact fun _ => width_mem (h.full _ _)
  · intro z v _ _
    exact v.same (fun j => by rw [endpoint_join];rfl)

omit dv fv in
theorem Pool.signature (h : Pool n s pool) (routes : Calc n s legs) :
    Calc n s (fun i => Route.signature (legs i)) := by
  unfold Route.signature;apply routes.map
  intro z p ctx
  exact p.fst.pair (p.snd.fst.pair ((h.pull Visit.i ctx).endpoint p.snd.fst p.snd.snd))

omit dv fv in
theorem Pool.roads (h : Pool n s pool) (routes : Calc n s legs) :
    Calc n s (fun i => Route.roads (legs i)) := by
  unfold Route.roads
  apply routes.flatMap
  intro z p ctx
  unfold Route.arcs
  apply ((h.pull Visit.i ctx).moves p.snd.fst p.snd.snd).map
  intro y e a
  exact (p.fst.pull Visit.i a).pair e

omit dv fv in
theorem MenuTime.units (h : MenuTime n s pool P N M) (routes : Calc n s legs) (color : Bool) :
    Ready n s (fun i => Route.units (P i) color (legs i)) := by
  apply (h.ground.roads routes).total
  intro J z p a ctx e
  have cost := ((h.length.pull p ctx).atArg e.snd).use
  have charge := (e.fst.eq (ctx.const color).calc).ite cost (ctx.const 0)
  exact (charge.ratDiv (h.grid.pull p ctx)).ceil.posPart.calc.same
    (fun j => by simp only [Route.ticks,exactFare,Route.distance,decide_eq_true_eq])

omit dv fv in
theorem Calc.costs (h : Calc n s bundle) :
    Ready n s (fun i => Route.costs (bundle i)) := by
  have f : Apply n s (fun i => (Route.first : Route.Record (V i) → Nat)) :=
    fun ⦃_ _⦄ _ _ _ t => t.snd.snd.fst
  have g : Apply n s (fun i => (Route.second : Route.Record (V i) → Nat)) :=
    fun ⦃_ _⦄ _ _ _ t => t.snd.snd.snd.fst
  exact (h.total f).pair (h.total g)

omit dv fv in
theorem Calc.reward (h : Calc n s bundle) :
    Ready n s (fun i => Route.reward (bundle i)) := by
  have f : Apply n s (fun i => (Route.gain : Route.Record (V i) → Rat)) :=
    fun ⦃_ _⦄ _ _ _ t => t.snd.snd.snd.snd.fst
  exact h.sumOn f

omit dv fv in
theorem MenuTime.score (h : MenuTime n s pool P N M) (r : Calc n s z) :
    Calc n s (fun i => scoreKey (P i) (z i)) :=
  (h.ground.signature r.fst).pair (r.fst.placements.length.calc.pair
    ((h.units r.fst true).calc.pair ((h.units r.fst false).calc.pair r.snd.costs.calc)))

theorem MenuTime.table (h : MenuTime n s pool P N M) (block : Calc n s X) (k : Nat)
    (plans : Calc n s rows) :
    Calc n s (fun i => Route.table (P i) (X i) k (N i) (M i) (rows i)) := by
  unfold Route.table
  exact plans.shelf (block.keys h.count h.cap k)
    (fun ⦃_ _⦄ p _ ctx t => (h.pull p ctx).score t)
    (fun ⦃_ _⦄ _ _ _ t => t.snd.reward.ratNeg.calc)

end OnlineRTSP.Bit
