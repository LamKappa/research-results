import Candidate.Offline2087.ChargeCode
import Candidate.Offline2087.PhaseCode
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Price Payment

open Circle
abbrev Entry (V : Type) := Cell × Outcome V
abbrev Report (V : Type) := Entry V × Walks V × Graph V × Graph V
section Selection
variable {V : Type} [DecidableEq V] (L : Layers V) (f : Offer.Flow V)
    (w : Offer.Flow.WindowData V) (R : Rotation V)
def enumerateRows :=
  (cells 0 f.h (f.mesh R)).flatMap fun z => (turn L R f.h z).all.map (Prod.mk z)
def beginAt := (enumerateRows L f R).headD ((0,0),[],0)
def quoteRow (x : Entry V) :=
  f.bill w.d (f.assign (candidate f x)) (f.offsets R x)
def pickRow :=
  cheapest (quoteRow f w R) (beginAt L f R) (enumerateRows L f R)
def runRow : Report V :=
  let x := pickRow L f w R
  let b := f.assign (candidate f x)
  let o := f.offsets R x
  let r := f.perform w (f.invoice w b o)
  (x,r,f.output w.d b o r,f.finalPairs w.d b o r)

variable {L f R}
theorem begin_mem (u : L.Good) (v : 0<f.h) (R : Rotation V) :
    beginAt L f R ∈ enumerateRows L f R := by
  have h : ∃ x, x ∈ enumerateRows L f R :=
    ((f.phases R v).combine (choices u R f.h)).inhabited
  unfold beginAt
  generalize enumerateRows L f R=r at *
  cases r with
  | nil => obtain ⟨_,n⟩ := h;contradiction
  | cons z r => exact .head _

variable {w}
theorem run_spec (u : L.Good) (d : f.Data) (link : forwardFlow L f)
    (pos : ∀ v, R.chosen v∈R.positions ∧ 0≤R.chosen v ∧ R.chosen v≤f.h)
    (h : 0<f.h) (setup : f.Setup w) (shrink : f.h ≤ f.M+1/2) :
    let z := runRow L f w R
    let g := z.2.2.1
    let m := z.2.2.2
    z.1 ∈ enumerateRows L f R ∧ Pairing g m ∧ parity (g++m) f.r f.r ∧
      sumOn (g++m) (fare w.d) ≤ Tail.cap+sumOn w.tree (fare w.d) ∧
      ∀ j<3, via w.d (w.root j) (w.root j) (Offer.Flow.tourList z.2.1 j) ≤
        Offer.Flow.due w.D (sumOn w.tree (fare w.d)) j :=
  charged u d link pos h w setup shrink (beginAt L f R) (begin_mem u h R)

end Selection

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {f : ∀ i, Offer.Flow (V i)} {w : ∀ i, Offer.Flow.WindowData (V i)}
    {x : ∀ i, V i} {e : ∀ i, Edge (V i)} {a : ∀ i, Tape (V i)}
    {t : ∀ i, ArcId (V i)} {p : I → Rat} {j : I → Nat}
    {o : ∀ i, V i → Bool} {R : ∀ i, Rotation (V i)} {z : I → Circle.Cell}

    {L : ∀ i, Layers (V i)} {b : ∀ i, Entry (V i)}
omit dv fv in
theorem Dial.outer (h : Dial n s V R) (c : Ready n s (fun i => (f i).h))
    (u : Calc n s b) : Apply n s (fun i => (f i).offsets (R i) (b i)) := by
  intro J y k v ctx p
  have r := (h.pull k ctx).phase (c.pull k ctx) (u.fst.use.pull k ctx) p
  exact (rear_code r).calc

theorem chooseRows (h : Desk n s V f w) (d : Source n s V L) (r : Dial n s V R)
    (valid : ∀ i, (L i).Good) (sl : ∀ i, (L i).slots=(f i).labels)
    (pos : ∀ i, 0<(f i).h) : Calc n s (fun i => pickRow (L i) (f i) (w i) (R i)) := by
  have q : Calc n s (fun i => enumerateRows (L i) (f i) (R i)) :=
    r.table d h.hours (d.labels.same sl) pos valid
  have nil : Calc n s (fun i => ([] : Tape (V i))) := PT.const q.input .tip
  have z := h.hours.const (0:Rat)
  have initial := q.headD ((z.pair z).calc.pair (nil.pair z.calc))
  apply q.cheapest initial (c:=fun i => quoteRow (f i) (w i) (R i))
  intro J y k v ctx p
  have a := h.pull k ctx
  have b := (r.pull k ctx).outer (f:=fun j => f (k j)) a.hours p
  exact (a.scoreRow p.snd.fst b).calc

theorem run_program (h : Desk n s V f w) (d : Source n s V L) (r : Dial n s V R)
    (valid : ∀ i, (L i).Good) (sl : ∀ i, (L i).slots=(f i).labels)
    (pos : ∀ i, 0<(f i).h) (nd : ∀ i, (f i).vs.Nodup) :
    Calc n s (fun i => runRow (L i) (f i) (w i) (R i)) := by
  have a := chooseRows h d r valid sl pos
  have b := r.outer (f:=f) h.hours a
  exact a.pair (h.settlement nd a.snd.fst b)

end Offline2087.Channel
