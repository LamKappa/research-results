import Candidate.ObservableCost
import Candidate.TrackOrder
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

theorem ReadDock.selected (h : ReadDock N s m r L) :
    Listed N s (fun i => (m i).pick (r i)) := by
  have z := h.requests.pair h.order
  apply z.branch
  intro J p q alternative
  have t := h.pre p
  have chart := t.board.propose t.cash t.partialRows q.1 q.2
  apply (chart.map (fun v => v.getD .direct)).same
  intro y
  have e : ((m (p y)).requests,(m (p y)).order)=q := alternative y
  rw [←e];rfl

theorem ReadDock.finalTest (h : ReadDock N s m r L) (a : Action) (o : List Nat) :
    Check N s (fun i => (m i).status)
      (fun i => a.quote (m i).status ((m i).cashAt (r i)) (m i).halvesAt
        (readStop o ((m i).cashAt (r i)) a.stop)) :=
  h.board.for_action h.cash h.partialRows (h.cash.heard o a.stop) a

theorem ReadDock.stamp (h : ReadDock N s m r L) (a : Action) :
    Ready N s (fun i => ((m i).firstCheck (r i) a).useTime) ∧
    Ready N s (fun i => addTime ((m i).firstCheck (r i) a).entry) := by
  constructor
  · apply h.order.byValue
    intro J p q same
    exact ((h.pre p).finalTest a q).useTime.same (fun j => by
      dsimp only [Dock.firstCheck];rw [same])
  · apply h.order.byValue
    intro J p q same
    exact ((h.pre p).finalTest a q).add.same (fun j => by
      dsimp only [Dock.firstCheck];rw [same])

end OnlineRTSP.Bit

