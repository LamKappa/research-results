import Candidate.Offline2087.TownCode
import Candidate.Offline2087.ReturnCode
import Candidate.Offline2087.EndTurn
namespace Offline2087.Roll
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Circle Channel
structure Data {I : Type} (n : I → Nat) (s : I → Expr) (C V : I → Type)
    [∀ i, Codec (C i)] [∀ i, Codec (V i)] (r : ∀ i, Roll (C i) (V i)) : Prop where
  town : InputTown n s C V (fun i => (r i).b)
  central : Apply n s (fun i => (r i).central)
  entry : Calc n s (fun i => (r i).entry)
  road : Calc n s (fun i => (r i).road)
  rate : Ready n s (fun i => (r i).ρ)
  length : Ready n s (fun i => (r i).h)
  start : Ready n s (fun i => (r i).s)
  prior : Apply n s (fun i => (r i).prior)
  steps : Ready n s (fun i => (r i).K)
namespace Data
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

    {r : ∀ i, Roll (C i) (V i)} {a : I → Circle.Cell} {H : I → Rat}

omit dc fc dv fv in
theorem pull (h : Data n s C V r) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Data (fun j => n (k j)) y (fun j => C (k j)) (fun j => V (k j)) (fun j => r (k j)) :=
  ⟨h.town.pull k ctx,h.central.pull k ctx,h.entry.pull k ctx,h.road.pull k ctx,
    h.rate.pull k ctx,h.length.pull k ctx,h.start.pull k ctx,h.prior.pull k ctx,h.steps.pull k ctx⟩

omit dv fv in
theorem home (h : Data n s C V r) : Calc n s (fun i => (r i).home) :=
  h.town.anchor.atArg (h.town.axis.place (h.length.const 1))

omit dc fc dv fv in
theorem visits (h : Data n s C V r) : Calc n s (fun i => (r i).visits) :=
  Orbit.list_code h.town.metric h.rate (h.start.const 0) h.entry h.road

omit dv fv in
theorem cells (h : Data n s C V r) (pos : ∀ i, 0<(r i).h) :
    Ready n s (fun i => (r i).cells) := by
  have m := (h.visits.map (fun _ => Prod.snd) (fun v _ => v.snd)).use
  have t := h.town.axis
  have z := t.labels.data.map (fun i => (r i).delay) (by
    intro y u ctx
    have clock := ((t.left.pull Visit.i ctx).atArg u).use
    exact ((ctx.const (0:Rat)).ratMax (clock.ratSub (h.start.pull Visit.i ctx))).calc)
  exact Circle.compute h.length (cuts_code h.length m z.use) pos

omit dv fv in
theorem stages (h : Data n s C V r) (v : Ready n s a) :
    Apply n s (fun i => (r i).stages (a i)) := by
  have x := Orbit.rotate_code h.length (mid_code v) h.visits
  have u := x.map (fun i p => (p.1,p.2+(r i).s))
    (fun p ctx => p.fst.pair (p.snd.use.ratAdd (h.start.pull Visit.i ctx)).calc)
  exact h.town.axis.rides u h.town.anchor

omit dv fv in
theorem recovery (h : Data n s C V r) (v : Ready n s a) :
    Recovery.Data n s C V (fun i => (r i).caseOf (a i)) :=
  ⟨h.town.chart.points,h.town.axis,h.home,h.town.first,h.town.marks,h.stages v,h.central,h.town.metric⟩

omit dc fc dv fv in
theorem budget (h : Data n s C V r) : Ready n s (fun i => (r i).budget) :=
  (h.steps.add ((h.steps.const 4).mul h.town.chart.points.data.length)).add (h.steps.const 1)

omit dc fc dv fv in
theorem limit (h : Data n s C V r) : Ready n s (fun i => (r i).limit) := by
  have v := (h.start.const 1).ratSub h.start
  exact (v.ratMul v).ratDiv ((v.const 2).ratMul h.length)

theorem select (h : Data n s C V r) (ok : ∀ i, (r i).Base) (pos : ∀ i, 0<(r i).h) :
    Calc n s (fun i => (r i).select) := by
  have v := (h.cells pos).calc
  have x : Calc n s (fun i => (r i).options) := by
    apply v.flatMap (fun i a =>
      (((r i).caseOf a).solve (r i).limit (r i).budget).toList.map (Prod.mk a))
    intro y a ctx
    have m := h.pull Visit.i ctx
    have data := m.recovery a.use
    have sol := data.solve (fun j => (ok j.i).recovery j.a) m.limit m.budget
      (fun j => (r j.i).budget_pos)
    exact sol.optionList.map (fun j => Prod.mk j.a) (fun w c => (a.pull Visit.i c).pair w)
  have nil : Calc n s (fun i => ([] : Graph (V i))) := PT.const h.road.input .tip
  exact x.headD ((h.start.const ((0:Rat),(0:Rat))).calc.pair nil)

theorem output (h : Data n s C V r) (ok : ∀ i, (r i).Base) (pos : ∀ i, 0<(r i).h) :
    Apply n s (fun i => (r i).output) := by
  have v := h.select ok pos
  exact AxisData.append h.prior (Island.programs h.town.chart.points h.town.axis h.town.marks
    (h.stages v.fst.use) (v.snd.append v.snd) h.central)

omit dv fv in
theorem simple (h : Data n s C V r) : Apply n s (fun i => (r i).simple) := by
  have z := h.entry.cons (h.road.append h.entry.singleton)
  exact AxisData.append h.prior
    (AxisData.loopAt (h.town.axis.place (h.length.const 1)) h.home z)
end Data
end Offline2087.Roll
