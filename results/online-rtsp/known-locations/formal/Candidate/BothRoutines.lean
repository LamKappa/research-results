import Candidate.UnifiedTail
import Candidate.ReplayLeader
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

variable {opt : ∀ i, Geo.Alternates (V i)}

theorem Pool.issuePlan (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (home : Calc N s o) (x : Calc N s x0) (data : Calc N s stops)
    (stamp : Ready N s time) (clock : Ready N s b) (arm : Ready N s mode)
    (initial : ∀ i, Admissible (pool i) (parts i) (stops i))
    (strict : ∀ i x y, (d i).d x y=0 → x=y) {f : Book} (f0 : ClosedBook f) :
    Calc N s (fun i => HeadRule.process f (d i) (pool i) (π i) (o i) (stops i)
      (x0 i) (time i) (b i) (mode i)) := by
  have basis := data.sumBasis
  have cap := (clock.const (7/25:Rat)).ratMul basis
  have zero := clock.const (0:Rat)
  have money := cap.ratMin (zero.ratMax clock)
  have start := stamp.ratAdd (zero.ratMax (clock.ratSub cap))
  have auth := fun i => cap_time (initial i) (b i)
  have extra := base.goFirst metric dates home x data start money initial auth strict f0
  have simple := base.stations metric dates data x home start (clock.const false) money zero initial
    (fun i => compatible (initial i) (auth i)) strict f0
  exact Calc.ifThen arm extra simple

theorem Pool.wholeEnding (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (home : Calc N s o) (x : Calc N s x0) (data : Calc N s stops)
    (stamp : Ready N s time) (clock : Ready N s b) (arm : Ready N s mode)
    (initial : ∀ i, Admissible (pool i) (parts i) (stops i))
    (strict : ∀ i x y, (d i).d x y=0 → x=y) {f : Book} (f0 : ClosedBook f)
    (options : Calc N s opt) (J : Nat) :
    Calc N s (fun i => completeRun f (d i) (pool i) (π i) (o i) (stops i) (x0 i)
      (time i) (b i) (mode i) J (opt i)) :=
  base.finalRun metric dates home data
    (base.issuePlan metric dates home x data stamp clock arm initial strict f0) options J

end OnlineRTSP.Bit

