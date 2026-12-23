import Candidate.FramesBounded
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

variable {leg : ∀ i, Leg (V i)} {frame0 : ∀ i, Listing.Record (V i)}

theorem Pool.readLeg (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (e : Calc N s leg) (f : Book) :
    Calc N s (fun i => Listing.readLeg f (d i) (pool i) (π i) (leg i)) := by
  have m := e.fst
  have time0 := m.snd.fst.use.ratAdd (metric.atArg (m.fst.pair e.snd.fst)).use
  exact base.atStation metric dates e.snd time0 m.snd.snd.snd.fst.use
    m.snd.snd.snd.snd.fst.use m.snd.snd.snd.snd.snd.use m.snd.snd.fst.use f

theorem Pool.extendFrame (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (e : Calc N s frame0) (a : Calc N s a0) (f : Book) :
    Calc N s (fun i => pushFrame f (d i) (pool i) (π i) (frame0 i) (a0 i)) := by
  have pair := e.fst.pair a
  have h := base.readLeg metric dates pair f
  have total := e.fst.snd.snd.snd.fst.use.ratSub a.snd.snd.fst.use
  have tail := total.calc.pair (h.snd.snd.fst.pair h.snd.snd.snd.fst)
  have state := a.fst.pair (h.fst.fst.pair (h.snd.fst.pair tail))
  exact state.pair (e.snd.append pair.singleton)

theorem Pool.scanFrames (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (data : Calc N s stops) (x : Calc N s x0)
    (t : Ready N s time) (m : Ready N s mode) (a : Ready N s b) (c : Ready N s H)
    (valid : ∀ i, Admissible (pool i) (parts i) (stops i))
    (cash : ∀ i, Listing.Feasible (stops i) (b i) (H i)) (strict : ∀ i x y, (d i).d x y=0 → x=y)
    {f : Book} (f0 : ClosedBook f) :
    Calc N s (fun i => frames f (d i) (pool i) (π i) (x0 i) (time i) (mode i) (stops i)
      (b i) (H i) (stops i)) := by
  have short := base.frames_fit metric data t a c valid cash strict f0 π x0 mode
  have initial := x.pair (t.pair (m.pair (data.sumBasis.pair (a.pair c)))).calc
  have empty : Calc N s (fun i => ([] : List (Leg (V i)))) := PT.const t.input .tip
  apply data.scan (fun i => frames f (d i) (pool i) (π i) (x0 i) (time i) (mode i) (stops i)
    (b i) (H i)) (initial.pair empty) short
  intro z el old ctx
  have h := (base.pull Visit.i ctx).extendFrame (metric.pull Visit.i ctx) (dates.pull Visit.i ctx) old el f
  exact h.same (fun _ => (frame_extend ..).symm)

theorem Pool.replayEvents (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (target : Calc N s y0) (a : Calc N s frame0) (f : Book) :
    Calc N s (fun i => replay f (d i) (pool i) (π i) (y0 i) (frame0 i)) := by
  have blocks := a.snd.map (fun i v => Listing.readLeg f (d i) (pool i) (π i) v)
    (fun leg w => (base.pull Visit.i w).readLeg (metric.pull Visit.i w) (dates.pull Visit.i w) leg f)
  have line := a.snd.flatMap (fun i v => driveLeg f (d i) (pool i) (π i) v) (by
    intro z leg ctx
    have loc := (base.pull Visit.i ctx).readLeg (metric.pull Visit.i ctx) (dates.pull Visit.i ctx) leg f
    have move := leg.fst.snd.fst.pair (leg.snd.fst.pair (ctx.const false).calc)
    exact move.cons loc.fst.snd.fst)
  have last := a.fst.snd.fst.pair (target.pair (a.code.const false).calc)
  have endAt := a.fst.snd.fst.use.ratAdd (metric.atArg (a.fst.fst.pair target)).use
  exact endAt.calc.pair ((line.append last.singleton).pair blocks)

theorem Pool.stations (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (data : Calc N s stops) (x : Calc N s x0) (y : Calc N s y0)
    (t : Ready N s time) (m : Ready N s mode) (a : Ready N s b) (c : Ready N s H)
    (valid : ∀ i, Admissible (pool i) (parts i) (stops i))
    (cash : ∀ i, Listing.Feasible (stops i) (b i) (H i)) (strict : ∀ i x y, (d i).d x y=0 → x=y)
    {f : Book} (f0 : ClosedBook f) :
    Calc N s (fun i => walk f (d i) (pool i) (π i) (y0 i) (stops i) (x0 i) (time i)
      (mode i) (b i) (H i)) := by
  have states := base.scanFrames metric dates data x t m a c valid cash strict f0
  exact (base.replayEvents metric dates y states f).same (fun _ => replayed ..)

end OnlineRTSP.Bit

