import Candidate.Offline2087.SecondPrice
import Candidate.Offline2087.TownBuild
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Channel Offer

variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {c : ∀ i, Axis (C i)} {x : ∀ i, C i} {z : ∀ i, V i} {t : I → Rat}
    {g f : ∀ i, Paint (C i) (V i)} {p : ∀ i, C i → List (V i)}
    {o : ∀ i, C i → V i} {d : ∀ i, Space (V i)}
    {l : ∀ i, List (Orbit.VisitAt (V i))} {u : ∀ i, List (V i)}
    {b : ∀ i, Town (C i) (V i)}
    {q : ∀ i, Color.Fraction (C i) (V i)}
    {w : ∀ i, Offer.Walks (V i)} {tree : ∀ i, Graph (V i)}
    {cover : ∀ i, List (V i)}

    {r : ∀ i, Roll (C i) (V i)} {K : I → Nat} {a : ∀ i, Tape (V i)}
    {id : ∀ i, ArcId (V i)} {cell : I → Circle.Cell}

omit dv fv in
theorem deadlines (h : InputTown n s C V b) : Apply n s (fun i => (b i).release) :=
  fun ⦃_ _⦄ k _ ctx v =>
    ((h.axis.left.pull k ctx).atArg ((h.first.pull k ctx).atArg v))

theorem peak_code (h : InputTown n s C V b) (u : Calc n s a) (x : Calc n s z) :
    Ready n s (fun i => peak (b i) (a i) (z i)) := by
  have g := u.map (fun _ => orient) (fun a _ => orientation a)
  have m := h.chart.points.data.masked (below_code h.chart.points g x)
  have r := deadlines h
  have v := m.cheapest x (c:=fun i x => -(b i).release x)
    (fun ⦃_ _⦄ k _ ctx p => ((r.pull k ctx).atArg p).use.ratNeg.calc)
  exact (r.atArg v).use

theorem penalty_code (h : InputTown n s C V b) (u : Calc n s a) :
    Ready n s (fun i => penalty (b i) (a i)) := by
  apply u.sumOn (f:=fun i => excess (b i) (a i))
  intro J y k t ctx v
  have s := h.pull k ctx
  have time := peak_code s (u.pull k ctx) (orientation v).snd
  have c := (s.metric.atArg (orientation v)).use
  exact (((c.const 2).ratMul c).ratMul
    ((c.const 0).ratMax (time.ratSub (c.const Tail.a)))).calc

theorem selection (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (big : ∀ i, 36/25<(b i).extent (q i)) :
    Calc n s (fun i => pick (b i) (q i)) := by
  have d := h.frame ok src valid
  have r := Orbit.dial_code (h.orbit src)
  have pos : ∀ i, 0<(b i).extent (q i) := fun i => by have := big i;grind
  have data := r.table src d.hours src.labels pos (fun i => ((ok i).timed (valid i)).toGood)
  have nil : Calc n s (fun i => ([] : Tape (V i))) := PT.const data.input .tip
  have z := d.hours.const (0:Rat)
  have initial := data.headD ((z.pair z).calc.pair (nil.pair z.calc))
  apply data.cheapest initial (c:=fun i => total (b i) (q i))
  intro J y k x ctx p
  have f := d.pull k ctx
  have phase := (r.pull k ctx).outer (f:=fun j => (b (k j)).data (q (k j))) f.hours p
  have price := f.scoreRow p.snd.fst phase
  have add := penalty_code (h.pull k ctx) p.snd.fst
  exact (price.ratAdd (add.ratDiv (price.const Tail.cap))).calc

attribute [local irreducible] pick
theorem record_code (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (big : ∀ i, 36/25<(b i).extent (q i)) :
    Calc n s (fun i => record (b i) (q i)) := by
  have v := selection h ok src valid big
  have d := h.frame ok src valid
  have r := Orbit.dial_code (h.orbit src)
  have phase := r.outer (f:=fun i => (b i).data (q i)) d.hours v
  exact v.pair (d.settlement (fun i => (ok i).schedule.data.vs_clean) v.snd.fst phase)
end Offline2087.Follow
