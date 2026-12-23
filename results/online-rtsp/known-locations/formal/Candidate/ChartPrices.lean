import Candidate.ReadQuay
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

theorem ReadDock.ring (h : ReadDock N s m r L) (v0 : Calc N s v) :
    Calc N s (fun i => (m i).rings (v i)) := by
  let blank : Calc N s (fun i => ([]:List (V i))) := PT.const v0.input .tip
  exact Calc.ifThen (h.raw.house h.late v0).isSome (h.left.atArg v0) blank

theorem ReadDock.remainder (h : ReadDock N s m r L) :
    Apply N s (fun i => (m i).groups.residual) := by
  intro Z z p x ctx v
  have a := h.pull p ctx
  have d := a.raw.ringCost a.late a.active a.left v
  exact d.calc.same (fun j => (congrFun (Dock.residual_eq (m (p j))) (x j)).symm)

theorem ReadDock.clients (h : ReadDock N s m r L) :
    Calc N s (fun i => (m i).groups.clients) :=
  h.raw.positiveCenters h.late h.root

theorem ReadDock.mu (h : ReadDock N s m r L) :
    Apply N s (fun i => (m i).groups.mu) := h.raw.faces h.late

theorem ReadDock.bins (h : ReadDock N s m r L) :
    ReadBins N s (fun i => Deterministic.bins (m i).groups) := by
  exact read_batches h.clients h.mu (fun i => by obtain ⟨_,a⟩ := h.valid i;exact a.book.mu_nonneg)

theorem ReadDock.rates (h : ReadDock N s m r L) :
    Apply N s (fun i => (m i).tariff.old) ∧
    Apply N s (fun i => (m i).tariff.reserve) := h.choice.snd.snd.pricesAt

theorem ReadDock.launch_prices (h : ReadDock N s m r L) :
    Values N s (fun i => (m i).launch.masses) ∧ Values N s (fun i => (m i).launch.remain) := by
  constructor
  · intro k
    exact (h.bins.totals h.mu k).same (fun i => by
      obtain ⟨_,a⟩ := h.valid i
      exact congrFun a.mass.symm k)
  · intro k
    exact (h.bins.totals h.remainder k).same (fun i => by
      obtain ⟨_,a⟩ := h.valid i
      exact congrFun a.balance.symm k)

theorem ReadDock.offered (h : ReadDock N s m r L) :
    Values N s (fun i => (m i).offer.old) ∧ Values N s (fun i => (m i).offer.reserve) :=
  ⟨h.bins.totals h.rates.1,h.bins.totals h.rates.2⟩

end OnlineRTSP.Bit

