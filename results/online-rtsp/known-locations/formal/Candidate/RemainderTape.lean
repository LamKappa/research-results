import Candidate.HandoffTape
import Candidate.BuyTime
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

variable {b : I→Lot} {u : I→Rat}

theorem Ready.bid (h : Ready N s b) :
    Ready N s (fun i => (b i).bid) := h.snd.fst.ratMul h.fst

theorem Ready.capped (h : Ready N s b) :
    Ready N s (fun i => (b i).capped) :=
  h.fst.ratMin ((h.fst.ratSub h.bid).ratAdd h.snd.snd.fst)

theorem Ready.applied (h : Ready N s b) (v : Ready N s u) :
    Ready N s (fun i => (b i).used (u i)) :=
  h.snd.snd.snd.ite (h.capped.ratMin v) (v.const 0)

theorem Ready.assigned (h : Ready N s b) (v : Ready N s u) :
    Ready N s (fun i => (b i).assigned (u i)) := by
  have top := (h.fst.ratSub h.bid).ratAdd h.snd.snd.fst
  have spend := h.snd.snd.snd.ite top (v.const 0)
  have off := h.snd.snd.snd.ite (top.ratSub h.capped) (v.const 0)
  exact (spend.ratSub off).ratSub (h.applied v)

theorem ReadDock.excess (h : ReadDock N s m r L) (x : Calc N s v) (a : Action) :
    Ready N s (fun i => (m i).overhead ((m i).decisionAt (r i) a) (v i)) := by
  have cap := h.amount x a
  have delay := h.raw.vertices.via x x (h.playAt x a).fst h.raw.metric
  have tag := x.member (h.hand a).snd.fst
  apply (tag.ite cap.capped ((h.time.const 0).ratMax (delay.ratSub cap.bid))).same
  intro j
  simp only [Dock.overhead,extraPaid,Dock.decisionAt,Refill.gap,decide_eq_true_eq]
  rfl

theorem ReadDock.debit (h : ReadDock N s m r L) (a : Action) :
    Ready N s (fun i => Advance.debit ((m i).amounts (r i) a)
      ((m i).overhead ((m i).decisionAt (r i) a)) (m i).X) := by
  apply h.active.sumOn
  intro J z p x ctx u
  have t := h.pull p ctx
  exact ((t.amount u a).applied (t.excess u a)).calc

theorem ReadDock.cashTime (h : ReadDock N s m r L) (a : Action) :
    Ready N s (fun i => (m i).cash ((m i).decisionAt (r i) a)) :=
  ((h.board.F.ratSub (h.stamp a).1).ratAdd (h.stamp a).2).ratSub (h.debit a)

end OnlineRTSP.Bit

