import Candidate.ChartPrices
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

variable {W : ∀ i, Route.Series (V i)}
omit dv fv in
theorem Calc.outgoing (h : Calc N s W) :
    Calc N s (fun i => Geo.outgoing (W i)) := by
  apply h.head.option (fun _ o => (o.map (fun a => a.2.2)).getD [])
  · exact PT.const h.input .tip
  · intro J z f a eq ctx u;exact u.snd.snd

theorem ReadDock.front (h : ReadDock N s m r L) : Calc N s (fun i => (m i).P) :=
  h.active.record (h.root.cons h.choice.snd.fst.outgoing)

theorem ReadDock.back (h : ReadDock N s m r L) : Calc N s (fun i => (m i).Q) :=
  h.active.record (h.choice.fst.cons h.choice.snd.fst.rest.outgoing)

omit fv in
theorem ReadDock.alternates (h : ReadDock N s m r L) :
    Calc N s (fun i => (m i).alternatives) :=
  h.loop.pair (h.choice.fst.pair
    (h.choice.snd.fst.outgoing.pair h.choice.snd.fst.rest.outgoing))

theorem ReadDock.chair (h : ReadDock N s m r L) (k : Index) :
    Calc N s (fun i => (m i).chair k) :=
  (h.bins.bucket k).headD h.root

omit fv in
theorem ReadDock.duration (h : ReadDock N s m r L) :
    Ready N s (fun i => (m i).offer.first) ∧ Ready N s (fun i => (m i).offer.second) :=
  ⟨h.raw.vertices.paidToll h.raw.metric h.choice.snd.fst true,
    h.raw.vertices.paidToll h.raw.metric h.choice.snd.fst false⟩

theorem ReadDock.sales (h : ReadDock N s m r L) {j : I→Nat} (x : Calc N s v) (k : Ready N s j) :
    Calc N s (fun i => (m i).paidArc (r i) (v i) (j i)) := by
  apply h.raw.offerHere h.early h.late h.root _ h.left h.rho _ x k
  · intro J z p t ctx a
    exact ((h.time.pull p ctx).ratLt (h.days p _ ctx a).use).calc
  · intro i;obtain ⟨_,u⟩ := h.valid i;exact u.old.stock

end OnlineRTSP.Bit

