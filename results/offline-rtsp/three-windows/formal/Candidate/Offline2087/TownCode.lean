import Candidate.Offline2087.RideCode
import Candidate.Offline2087.Town
import Candidate.Offline2087.TimetableCode
import Candidate.Offline2087.SourceDesk

namespace Offline2087
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Channel

structure InputTown {I : Type} (n : I → Nat) (s : I → Expr) (C V : I → Type)
    [∀ i, Codec (C i)] [∀ i, Codec (V i)] (b : ∀ i, Town (C i) (V i)) : Prop where
  chart : Color.Supplied n s C V (fun i => (b i).sys)
  marks : Apply n s (fun i => (b i).marks)
  anchor : Apply n s (fun i => (b i).anchor)
  first : Apply n s (fun i => (b i).first)
  metric : Apply n s (fun i => fare (b i).d)
  diameter : Ready n s (fun i => (b i).D)
  tree : Calc n s (fun i => (b i).tree)

namespace InputTown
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


omit dc fc dv fv in
theorem pull (h : InputTown n s C V b) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    InputTown (fun j => n (k j)) y (fun j => C (k j)) (fun j => V (k j)) (fun j => b (k j)) :=
  ⟨h.chart.pull k ctx,h.marks.pull k ctx,h.anchor.pull k ctx,h.first.pull k ctx,
    h.metric.pull k ctx,h.diameter.pull k ctx,h.tree.pull k ctx⟩

omit dv fv in
theorem axis (h : InputTown n s C V b) :
    AxisData n s C (fun i => (b i).axis) := by
  refine ⟨h.chart.colors,h.chart.first,?_,?_⟩
  · intro J y k x ctx p
    exact ((h.marks.pull k ctx).atArg p).empty.not.calc
  · intro J y k x ctx p
    exact ((h.chart.pull k ctx).clock p).calc

omit dv fv in
theorem window (h : InputTown n s C V b) (j : Nat) :
    Calc n s (fun i => (b i).setup.root j) :=
  h.anchor.atArg (h.axis.place (h.diameter.const (Offer.Flow.time j)))

theorem frame (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i)) :
    Desk n s V (fun i => (b i).data (q i)) (fun i => (b i).setup) :=
  src.supply (w:=fun i => (b i).setup) (fun i => (ok i).timed (valid i))
    h.metric h.tree (fun j _ => h.window j) h.diameter

omit fc in
theorem orbit (h : InputTown n s C V b) (src : Source n s V (fun i => (b i).L (q i))) :
    Calc n s (fun i => (b i).visits (q i)) := by
  have t := src.static h.metric
  have p := Program.via h.metric src.root t
  exact Orbit.list_code h.metric (p.ratDiv (src.extent h.metric))
    (h.diameter.const 0) h.chart.start t

theorem run (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (big : ∀ i, 36/25<(b i).extent (q i)) :
    Calc n s (fun i => (b i).report (q i)) :=
  run_program (h.frame ok src valid) src (Orbit.dial_code (h.orbit src))
    (fun i => ((ok i).timed (valid i)).toGood) (fun _ => rfl)
    (fun i => by have t := big i;change 0<(b i).extent (q i);grind)
    (fun i => (ok i).schedule.data.vs_clean)

theorem initial (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (big : ∀ i, 36/25<(b i).extent (q i)) :
    Apply n s (fun i => (b i).pre (q i)) ∧ Calc n s (fun i => (b i).residual (q i)) := by
  have x := h.run ok src valid big
  have z := Orbit.rotate_code (src.extent h.metric) (mid_code x.fst.fst.use) (h.orbit src)
  exact ⟨Pre.program h.axis h.anchor z x.snd.fst,
    (x.snd.snd.fst.append x.snd.snd.snd).append (h.tree.append h.tree)⟩

theorem conditioned (h : InputTown n s C V b) (answer : ∀ i, (b i).sys.solve=some (q i)) :
    Source n s V (fun i => (b i).L (q i)) := by
  let T := fun i => (b i).sys.answer.getD []
  have nil : Calc n s (fun i =>
      ([] : List (Color.Key (C i) (V i) × Rat))) := PT.const h.tree.input .tip
  have data : Calc n s T := h.chart.answer.getD nil
  have get := data.table (h.diameter.const 0).calc
  have e (i) : Color.System.fromPoint (Stored.lookup 0 (T i))=q i := by
    have p := answer i
    unfold T
    rw [Color.System.solve] at p
    cases k : (b i).sys.answer with
    | none => rw [k] at p;contradiction
    | some w => rw [k] at p;exact Option.some.inj p
  apply h.chart.source (need:=fun i => (b i).number) (F:=q)
  · intro J y k x ctx p
    have r := (get.pull k ctx).atArg (Color.Supplied.Y p.fst p.snd)
    exact r.same (fun j => by dsimp only;rw [←e (k j)];rfl)
  · intro J y k x ctx p
    have r := (get.pull k ctx).atArg (Color.Supplied.X p.fst p.snd)
    exact r.same (fun j => by dsimp only;rw [←e (k j)];rfl)
end InputTown
end Offline2087
