import Candidate.LeaderBytes
import Candidate.SpendRecords
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network HeadRule
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool left : ∀ i, List (V i)} {o : ∀ i, V i} {d : ∀ i, Network.Space (V i)}
    {π : ∀ i, V i → Rat} {time delay K : I → Rat} {mode : I → Bool}
    {reads : I → Listing.Journal} {z : ∀ i, Refill.Payment (V i)}
    {out : ∀ i, Listing.Output (V i)}
variable {a0 : ∀ i, Listing.Station (V i)} {stops : ∀ i, List (Listing.Station (V i))}
    {x0 y0 : ∀ i, V i} {active : I → Bool} {ep : ∀ i, Refill.Episode (V i)}
    {token : ∀ i, Listing.Trip (V i)} {parts : ∀ i, V i → List (V i)}
variable {leg : ∀ i, Leg (V i)} {frame0 : ∀ i, Listing.Record (V i)}
variable {gain : I → Rat} {episode : ∀ i, Refill.Episode (V i)}

theorem Pool.boostStep (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (site : Calc N s a0) (stamp : Ready N s time) (total : Ready N s R)
    (clock : Ready N s b) (f : Book) :
    Calc N s (fun i => advanced f (d i) (pool i) (π i) (a0 i) (time i) (R i) (b i)) := by
  have p0 := clock.ratDiv total
  have basis := site.snd.snd.fst.use
  have X0 := basis.ratDiv total
  have cost := base.headMove metric dates site.fst site.snd.fst stamp total p0 X0 (stamp.const 0) 193 0
  have finish := base.payWhole metric dates site.fst cost.fst
  have main := (site.fst.centerBit site.snd.snd.snd.use dates finish).pair cost.snd
  have first := base.atStation metric dates site stamp total clock (stamp.const 0) (stamp.const false) f
  have high := base.atStation metric dates site stamp total clock (stamp.const 0)
    (p0.ratLe (stamp.const (1/40:Rat))) f
  refine (Calc.ifThen (X0.ratLe (stamp.const (1/20:Rat))) first
    (Calc.ifThen ((stamp.const (13/20:Rat)).ratLe X0) high main)).same ?_
  intro i
  simp only [advanced,settleArea,decide_eq_true_eq]

theorem Pool.boostLeg (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (code : Calc N s leg) (f : Book) :
    Calc N s (fun i => headOn f (d i) (pool i) (π i) (leg i)) := by
  have t0 := code.fst.snd.fst.use.ratAdd (metric.atArg (code.fst.fst.pair code.snd.fst)).use
  exact base.boostStep metric dates code.snd t0 code.fst.snd.snd.snd.fst.use
    code.fst.snd.snd.snd.snd.fst.use f

omit dv fv in
theorem Calc.joinStation (o0 : Calc N s o) (t : Ready N s time) (b : Calc N s out)
    (u : Calc N s token) :
    Calc N s (fun i => Listing.connect (o i) (time i) (out i) (token i)) :=
  let v := t.calc.pair (o0.pair (t.const false).calc)
  u.fst.pair ((v.singleton.append (b.fst.snd.fst.append u.snd.fst)).pair (b.cons u.snd.snd))

end OnlineRTSP.Bit

