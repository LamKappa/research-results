import Candidate.BackChoiceBits
import Candidate.RealExit
import Candidate.FinishBits
namespace OnlineRTSP.Bit
open Stack Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}
variable {R q B cost bill : I → Rat} {st : ∀ i, List (V i × Rat)} {at0 : I → Rat}

variable {live left early : ∀ i, List (V i)} {kind : I → Bool}

variable {r : ∀ i, V i → Rat} {time part H W shift alpha : I → Rat}
    {ep : ∀ i, Refill.Episode (V i)} {jour : ∀ i, Refill.Tour (V i)}


theorem Pool.inspect (base : Pool n s pool) (dates : Apply n s r)
    (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time) :
    Calc n s (fun i => Refill.inspect (pool i) (o i) (left i) (r i) (time i)) := by
  unfold Refill.inspect Geo.notReady
  apply base.data.filter
  intro z x ctx
  have date := (dates Visit.i (fun j => j.a) ctx x).use
  exact (x.eq (root.pull Visit.i ctx)).or
    ((x.member (jobs.pull Visit.i ctx)).and ((now.pull Visit.i ctx).ratLt date))

theorem Pool.quoted (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time) :
    Ready n s (fun i => Refill.quote (d i) (pool i) (o i) (left i) (r i) (time i)) :=
  base.price (base.inspect dates root jobs now) metric

theorem Pool.tryFill (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time)
    (mode : Ready n s kind) (share : Ready n s q) :
    Calc n s (fun i => Refill.fixedPlan (d i) (pool i) (o i) (left i)
      (kind i) (q i) (r i) (time i)) :=
  base.refill metric mode root (base.inspect dates root jobs now) jobs share

omit dv fv in
theorem Pool.perform (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (root : Calc n s o) (now : Ready n s time) (debit : Ready n s B) (plan : Calc n s rides) :
    Calc n s (fun i => Refill.perform (d i) (o i) (time i) (B i) (rides i)) := by
  have dist := base.via root root plan.fst metric
  have extra := (now.const 0).ratMax (dist.ratSub debit)
  have exit0 := (now.ratAdd debit).ratAdd extra
  exact exit0.calc.pair ((base.carry metric root root now plan.fst).pair plan.snd)

theorem Pool.trySlot (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time)
    (share : Ready n s q) (size : Ready n s B) :
    Calc n s (fun i => Refill.round (d i) (pool i) (o i) (left i) (q i) (B i) (r i) (time i)) :=
  base.perform metric root now (share.ratMul size)
    (base.tryFill metric dates root jobs now (now.const false) share)

theorem Ready.cheaper (share : Ready n s q) :
    Ready n s (fun i => Refill.cheaper (q i)) := (share.const (1/2:Rat)).ratLt share

theorem Ready.pieceRate (share : Ready n s q) : Ready n s (fun i => Refill.rate (q i)) :=
  ((share.const 2).ratMul share).ratMin (share.ratAdd (share.const (1/2:Rat)))

theorem Ready.saving (v : Ready n s W) (size : Ready n s B) (share : Ready n s q) :
    Ready n s (fun i => Refill.saving (q i) (B i) (W i)) :=
  (v.const 0).ratMax ((share.ratMul size).ratSub (share.pieceRate.ratMul (v.ratMin size)))

theorem Pool.stay (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time)
    (share : Ready n s q) (size : Ready n s B) :
    Calc n s (fun i => Refill.stay (d i) (pool i) (o i) (left i)
      (q i) (B i) (r i) (time i)) := by
  have y := base.quoted metric dates root jobs now
  have yes := (y.const 0).ratLt (y.saving size share)
  have plan := base.tryFill metric dates root jobs now share.cheaper share
  have none0 : Calc n s (fun i => ([] : List (V i))) := PT.const jobs.input .tip
  exact (Calc.ifThen yes plan (none0.pair jobs)).same
    (fun _ => by simp only [Refill.stay,decide_eq_true_eq])

end OnlineRTSP.Bit
