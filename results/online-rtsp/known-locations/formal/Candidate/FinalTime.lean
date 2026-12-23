import Candidate.ZipTime
import Candidate.FinishBits
import Candidate.ClockFields
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network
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

variable {bags : ∀ i, List (Listing.Parcel (V i))} {centers : ∀ i, List (V i)}

omit dv fv in
theorem Calc.packLeft (stations : Calc N s stops) (result : Calc N s token) :
    Calc N s (fun i => luggage (stops i) (token i).2.2) := by
  have links := stations.zip result.snd.snd
  have pairs := links.map (fun _ z => (z.1.1,z.2.1.2.2)) (fun a _ => a.fst.fst.pair a.snd.fst.snd.snd)
  exact pairs.filter (fun _ x => !x.2.isEmpty) (fun a _ => a.snd.empty.not)

theorem Pool.requested (base : Pool N s pool) (origin : Calc N s o) (p : Calc N s bags) :
    Calc N s (fun i => Geo.wanted (pool i) (o i) (bags i)) := by
  have keys := p.map (fun _ => Prod.fst) (fun t _ => t.fst)
  apply base.data.filter (fun i v => decide (v=o i) || decide (v∈(bags i).map Prod.fst))
  intro z v ctx
  exact (v.eq (origin.pull Visit.i ctx)).or (v.member (keys.pull Visit.i ctx))

theorem Calc.orderBags (p : Calc N s bags) (site : Calc N s centers) :
    Calc N s (fun i => unpack (ordered (bags i) (centers i))) := by
  have list := site.flatMap (fun i => Listing.bin (bags i)) (by
    intro z x ctx
    apply (p.pull Visit.i ctx).filter (fun j a => decide (a.1=j.a))
    intro u b w
    exact b.fst.eq (x.pull Visit.i w))
  exact list.flatMap (fun _ => Prod.snd) (fun x _ => x.snd)

variable {raw current : ∀ i, List (V i)} {opt : ∀ i, Geo.Alternates (V i)}

theorem Pool.extraTest (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (origin : Calc N s o) (active : Calc N s centers) (road : Calc N s raw)
    (head : Calc N s current) :
    Calc N s (fun i => Geo.amend (d i) (o i) (centers i) (raw i) (current i)) := by
  have keys := origin.cons road
  have meet := active.every (test:=fun i v => decide (v∈o i::raw i))
    (fun ⦃_ _⦄ p _ ctx w => (w.member (keys.pull p ctx)).calc)
  have cut := (active.erase origin).record road
  have score := base.via origin origin cut metric
  have old := base.via origin origin head metric
  exact Calc.ifThen (meet.and (score.ratLe old)) cut head

theorem Pool.bestReturn (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (origin : Calc N s o) (active : Calc N s centers) (choices : Calc N s opt) (J : Nat) :
    Calc N s (fun i => Geo.bestExit (d i) (o i) (centers i) (opt i) J) := by
  have first := base.near metric active origin (Geo.method J)
  have old := base.extraTest metric origin active choices.fst first
  have initial := choices.snd.snd.fst
  have rear := choices.snd.snd.snd
  have both := base.extraTest metric origin active (initial.append rear) old
  have rev := rear.reverse.append (choices.snd.fst.cons rear)
  exact base.extraTest metric origin active rev both

theorem Pool.lastJobs (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (origin : Calc N s o) (stations : Calc N s stops) (result : Calc N s token) (choices : Calc N s opt) (J : Nat) :
    Calc N s (fun i => Geo.lastOrder (d i) (pool i) (o i) (stops i) (token i) J (opt i)) := by
  have kept := stations.packLeft result
  have requested := base.requested origin kept
  have connection := base.bestReturn metric origin requested choices J
  exact kept.orderBags (origin.cons connection)

theorem Pool.finalRun (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (origin : Calc N s o) (stations : Calc N s stops)
    (result : Calc N s token) (choices : Calc N s opt) (J : Nat) :
    Calc N s (fun i => Geo.completeTrip (d i) (pool i) (o i) (π i) (stops i) (token i) J (opt i)) := by
  have jobs := base.lastJobs metric origin stations result choices J
  have ride := base.finishAt metric dates origin origin result.fst.use jobs
  exact ride.fst.pair (result.snd.fst.append ride.snd)

end OnlineRTSP.Bit
