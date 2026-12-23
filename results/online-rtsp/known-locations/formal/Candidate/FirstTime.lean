import Candidate.ScheduledPaths
namespace OnlineRTSP.Bit
open Stack Route Network Deterministic
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}

variable {profit : ∀ i, V i → Rat} {required : ∀ i, V i → Bool}
    {rack : ∀ i, V i → Tariff} {entry : ∀ i, V i × Plan (V i)}
    {project : ∀ i, V i → V i} {time rate : I → Rat} {A : I → Launch}
    {r : ∀ i, V i → Rat}


omit dv fv in
theorem Pool.paidToll (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (path : Calc n s legs) (c : Bool) :
    Ready n s (fun i => Route.toll (d i) c (legs i)) := by
  apply (h.roads path).sumOn
  intro J z p a ctx e
  have charge := ((metric.pull p ctx).atArg e.snd).use
  exact ((e.fst.eq (ctx.const c).calc).ite charge (ctx.const 0)).calc.same
    (fun _ => by simp only [exactFare,distance,decide_eq_true_eq])

omit dv fv in
theorem Calc.frontRoute (h : Calc n s z) :
    Calc n s (fun i => firstRoad (z i)) := by
  exact h.fst.listCases (fun i path => firstRoad (path,(z i).2))
    (PT.const h.input .tip) (fun _ _ _ _ _ a _ => a.snd.snd)

theorem Calc.penalty (h : Calc n s X) (o : Calc n s a) (m : Apply n s profit) (walk : Calc n s Y) :
    Ready n s (fun i => omitted (X i) (a i) (profit i) (Y i)) := by
  apply h.sumOn
  intro J z p x ctx v
  have visited := (o.cons walk).pull p ctx
  have value := (m p x ctx v).use
  exact ((v.member visited).ite (ctx.const 0) value).calc.same
    (fun _ => by simp only [decide_eq_true_eq])

theorem Pool.scoring (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (x : Calc n s X) (o : Calc n s a) (m : Apply n s profit) (price : Ready n s rate) :
    Apply n s (fun i => firstCost (d i) (X i) (a i) (profit i) (rate i)) := by
  intro J z p y ctx walk
  have fare0 := (h.pull p ctx).road (o.pull p ctx) walk (metric.pull p ctx)
  have rest := (x.pull p ctx).penalty (o.pull p ctx) (m.pull p ctx) walk
  exact (fare0.ratAdd ((price.pull p ctx).ratMul rest)).calc

theorem Pool.firstPass (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (x : Calc n s X) (o : Calc n s a) (m : Apply n s profit) (price : Ready n s rate)
    (spec : Accuracy) (full : Calc n s Y) :
    Calc n s (fun i => Route.firstPass (d i) (X i) (a i) (profit i) (rate i) spec (Y i)) := by
  have all : Apply n s (fun i (_ : V i) => true) := fun ⦃_ _⦄ _ _ ctx _ => (ctx.const true).calc
  have scale : Apply n s (fun i (v : V i) => rate i*profit i v) :=
    fun ⦃_ _⦄ p z ctx v => ((price.pull p ctx).ratMul (m p z ctx v).use).calc
  have table := h.pairBook x o o spec (h.bounty metric x all scale)
  have roads := table.map (fun _ => firstRoad) (fun r _ => r.frontRoute)
  exact roads.cheapest (full.append o.singleton) (h.scoring metric x o m price)

end OnlineRTSP.Bit
