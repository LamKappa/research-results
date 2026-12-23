import Candidate.SlotBits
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


theorem Ready.fixedPow (v : Ready n s W) (k : Nat) : Ready n s (fun i => W i^k) := by
  induction k with
  | zero => exact (v.const (1:Rat)).same (fun _ => (Rat.pow_zero _).symm)
  | succ k ih => exact (ih.ratMul v).same (fun _ => (Rat.pow_succ ..).symm)

theorem Ready.firstRatio (share : Ready n s q) (p : Ready n s part) (ratio : Ready n s W) :
    Ready n s (fun i => Refill.ratioStart (part i) (q i) (W i)) :=
  let u := (p.const 1).ratSub p
  (share.ratSub u).ratDiv (p.ratAdd (((p.const 2).ratMul u).ratMul ratio))

theorem Ready.following (z : Ready n s q) (size : Ready n s B) (price : Ready n s W) :
    Ready n s (fun i => Refill.following (q i) (B i) (W i)) :=
  (((z.const 1).ratSub z).ratMul size).ratAdd
    (((z.const 2).ratMul z).ratMul (price.ratMin size))

theorem Pool.sequence (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time)
    (share : Ready n s q) (size : Ready n s B) (offset : Ready n s shift) (k : Nat) :
    Calc n s (fun i => Refill.sequence (d i) (pool i) (o i) (q i) (r i) k
      (left i) (time i) (B i) (shift i)) := by
  induction k generalizing left time B shift with
  | zero =>
    have empty : Calc n s (fun i => ([] : Drive.Script (V i))) := PT.const now.input .tip
    exact (now.calc.pair (empty.pair jobs)).pair (now.const ([] : List Refill.Check)).calc
  | succ k ih =>
    have step := base.trySlot metric dates root jobs now share size
    have newSize := ((size.const 1).ratSub share).ratMul size
    have next := offset.ratAdd (share.ratMul size)
    have u := ih step.snd.snd step.fst.use newSize next
    have receipt := base.quoted metric dates root jobs now
    have check := offset.calc.pair (now.calc.pair receipt.calc)
    have log := step.snd.fst.append u.fst.snd.fst
    exact (u.fst.fst.pair (log.pair u.fst.snd.snd)).pair (check.cons u.snd)

theorem Pool.staged (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time)
    (share : Ready n s q) (piece : Ready n s part) (size : Ready n s B) (k : Nat) :
    Calc n s (fun i => Refill.staged (d i) (pool i) (o i) (q i) (part i) k (B i)
      (left i) (r i) (time i)) := by
  have v := base.quoted metric dates root jobs now
  have p := ((piece.const 1).ratSub piece).fixedPow k
  have z := share.firstRatio p ((v.ratMin size).ratDiv size)
  have initial := base.trySlot metric dates root jobs now z size
  have near := z.following size v
  have g := base.sequence metric dates root initial.snd.snd initial.fst.use piece near (z.ratMul size) k
  have trace := initial.snd.fst.append g.fst.snd.fst
  exact (g.fst.fst.pair (trace.pair g.fst.snd.snd)).pair g.snd

theorem Pool.depart (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time)
    (share : Ready n s q) (coeff : Ready n s alpha) (size : Ready n s B) :
    Calc n s (fun i => Refill.depart (d i) (pool i) (o i) (left i)
      (q i) (alpha i) (B i) (r i) (time i)) := by
  have act := base.tryFill metric dates root jobs now share.cheaper share
  have played := base.perform metric root now (share.ratMul size) act
  have first := played.pair (now.const ([] : List Refill.Check)).calc
  have second := base.staged metric dates root jobs now share (coeff.ratDiv (coeff.const 64)) size 32
  exact (Calc.ifThen (coeff.ratEq (coeff.const 0)) first second).same
    (fun _ => by simp only [Refill.depart,decide_eq_true_eq])

end OnlineRTSP.Bit
