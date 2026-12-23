import Candidate.ViewOrder
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

theorem ReadDock.previous (h : ReadDock N s m r L) (a : Calc N s v) :
    Calc N s (fun i => (m i).former (v i)) ∧ Calc N s (fun i => (m i).following (v i)) :=
  ⟨(h.front.atPlace a).fst,(h.front.atPlace a).snd.rest⟩

theorem ReadDock.reading (h : ReadDock N s m r L) (a : Calc N s v) :
    Ready N s (fun i => (m i).reading (v i)) := by
  have path := (h.previous a).1
  have ride := h.raw.vertices.via h.root a path h.raw.metric
  have W : Apply N s (fun i y => ((m i).baseline y).2) := by
    intro J z p x ctx v
    have val := (h.remainder p x ctx v).use
    have bit := v.member (h.back.pull p ctx)
    exact (bit.ite (ctx.const 0) val).calc.same
      (fun j => by simp [Dock.baseline];split <;> rfl)
  exact (h.time.ratAdd ride).ratAdd (path.sumOn W)

theorem ReadDock.rateNow (h : ReadDock N s m r L) (a : Calc N s v)
    (u : Ready N s time) :
    Ready N s (fun i => Refill.quote (m i).d (m i).pool (v i) ((m i).rings (v i)) (r i) (time i)) :=
  h.raw.vertices.quoted h.raw.metric h.days a (h.ring a) u

theorem ReadDock.realized (h : ReadDock N s m r L) (a : Calc N s v) :
    Ready N s (fun i => (m i).realized (r i) (v i)) :=
  (h.rates.1.atArg a).use.ratMin (h.rateNow a (h.reading a))

theorem ReadDock.cash (h : ReadDock N s m r L) : Pocket N s (fun i => (m i).cashAt (r i)) := by
  refine ⟨h.offered.1,?_,h.offered.2⟩
  intro k
  have yes := h.order.test (fun o => decide (k.val∈o))
  exact (yes.ite (h.realized (h.chair k)) (h.time.const 0)).same
    (fun i => by simp [Dock.cashAt,actualPrices,Dock.live])

end OnlineRTSP.Bit

