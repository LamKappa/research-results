import Candidate.FirstStopBits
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

variable {list : ∀ i, List (Leg (V i))} {q0 : ∀ i, Listing.State (V i)}

theorem Pool.mainCost (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (home : Calc N s o) (end0 : Calc N s q0)
    (tickets : Calc N s list) (strict : ∀ i x y, (d i).d x y=0 → x=y)
    {f : Book} (f0 : ClosedBook f)
    (valid : ∀ i, mainFit f (d i) (pool i) (parts i) (π i) (list i)) :
    Calc N s (fun i => fromMain f (d i) (pool i) (π i) (o i) (q0 i) (list i)) := by
  apply tickets.listCases (fun i => fromMain f (d i) (pool i) (π i) (o i) (q0 i))
  · have path := metric.atArg (end0.fst.pair home)
    have clock := end0.snd.fst.use
    have arrival := clock.ratAdd path.use
    have move := clock.calc.pair (home.pair (clock.const false).calc)
    have empty : Calc N s (fun i => ([] : List (Listing.Output (V i)))) := PT.const clock.input .tip
    exact arrival.calc.pair (move.singleton.pair empty)
  · intro J z p v after eq ctx a b
    have g := base.pull p ctx
    have h := metric.pull p ctx
    have r := dates.pull p ctx
    have paid := g.boostLeg h r a f
    have items := b.map (fun _ => Prod.snd) (fun x _ => x.snd)
    have fit := fun j => valid (p j) (v j) (after j) (eq j)
    have continue0 := g.stations h r items a.snd.fst (home.pull p ctx)
      paid.fst.fst.use paid.snd.fst.use paid.snd.snd.fst.use paid.snd.snd.snd.fst.use
      (parts:=fun j => parts (p j)) (fun j => (fit j).1) (fun j => (fit j).2) (fun _ => strict _) f0
    exact a.snd.fst.joinStation a.fst.snd.fst.use paid continue0

theorem Pool.dispatchLead (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (f : Book) (before : Calc N s list)
    (later : Calc N s token) :
    Calc N s (fun i => ((token i).1,
      (list i).flatMap (driveLeg f (d i) (pool i) (π i))++(token i).2.1,
      (list i).map (Listing.readLeg f (d i) (pool i) (π i))++(token i).2.2)) := by
  have entries := before.map (fun i v => Listing.readLeg f (d i) (pool i) (π i) v)
    (fun leg w => (base.pull Visit.i w).readLeg (metric.pull Visit.i w) (dates.pull Visit.i w) leg f)
  have line := before.flatMap (fun i v => driveLeg f (d i) (pool i) (π i) v) (by
    intro z leg ctx
    have loc := (base.pull Visit.i ctx).readLeg (metric.pull Visit.i ctx) (dates.pull Visit.i ctx) leg f
    have move := leg.fst.snd.fst.pair (leg.snd.fst.pair (ctx.const false).calc)
    exact move.cons loc.fst.snd.fst)
  exact later.fst.pair ((line.append later.snd.fst).pair (entries.append later.snd.snd))

theorem Pool.goFirst (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (home : Calc N s o) (x : Calc N s x0) (data : Calc N s stops)
    (stamp : Ready N s time) (clock : Ready N s b)
    (initial : ∀ i, Admissible (pool i) (parts i) (stops i))
    (fund : ∀ i, HeadRule.allowed (stops i) (b i))
    (strict : ∀ i x y, (d i).d x y=0 → x=y) {f : Book} (f0 : ClosedBook f) :
    Calc N s (fun i => boosted f (d i) (pool i) (π i) (o i) (b i) (stops i) (x0 i) (time i)) := by
  have prefix0 := base.scanFrames metric dates data x stamp (stamp.const false) clock (stamp.const 0)
    initial (fun i => compatible (initial i) (fund i)) strict f0
  have sliced := prefix0.snd.splitLight
  have ready := base.mainCost metric dates home prefix0.fst sliced.snd strict f0
    (parts:=parts) (fun i => mainFit_ok f0 (strict i) (initial i) (fund i) _ _ _)
  exact (base.dispatchLead metric dates f sliced.fst ready).same (fun i =>
    same_record f (d i) (pool i) (π i) (o i) (x0 i) (time i) (b i) (stops i))

end OnlineRTSP.Bit

