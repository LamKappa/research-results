import Candidate.BackPatchBits
namespace OnlineRTSP.Bit
open Network Stack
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


theorem Pool.backChoice (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (high : Ready n s kind) (root : Calc n s o) (v : Calc n s live) (need : Calc n s left)
    (share : Ready n s q) :
    Calc n s (fun i => Refill.choose (d i) (kind i) (o i) (pool i) (live i) (left i) (q i)) := by
  have method := base.refillSample metric high root v need share
  have menu := (base.offsets need root metric share).calc
  have total := (base.via root root need metric).calc
  have cmp : Apply n s (fun i z => Network.via (d i) (o i) (o i)
      (Refill.sample (d i) (kind i) (o i) (pool i) (live i) (left i) (q i) z).2) := by
    intro J z p x ctx point
    have home := root.pull p ctx
    have res := method p x ctx point
    exact ((base.pull p ctx).via home home res.snd (metric.pull p ctx)).calc
  exact method.atArg (menu.cheapest (menu.headD total) cmp)

theorem Pool.refill (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (high : Ready n s kind) (root : Calc n s o) (v : Calc n s live) (need : Calc n s left)
    (share : Ready n s q) :
    Calc n s (fun i => Refill.offer (d i) (kind i) (o i) (pool i) (live i) (left i) (q i)) := by
  have front := need.without v
  have home := base.travel v root metric
  have trial := base.backChoice metric high root v need share
  have empty : Calc n s (fun i => ([] : List (V i))) := PT.const need.input .tip
  have skip := empty.pair need
  have same := (base.via root root need metric).ratEq (share.const 0)
  have tr := Calc.ifThen same skip trial
  have now := Calc.ifThen (share.ratEq (share.const 1)) (front.pair home) tr
  exact (Calc.ifThen (share.ratEq (share.const 0)) skip now).same
    (fun _ => by simp only [Refill.offer,Refill.completeNow,Refill.aboard,decide_eq_true_eq])

end OnlineRTSP.Bit
