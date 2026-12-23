import Candidate.ServiceWork
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

theorem ReadDock.servedLater (h : ReadDock N s m r L) (a : Action) :
    Calc N s (fun i =>
      let d := (m i).decisionAt (r i) a
      updated (m i).done (m i).X ((m i).flags d (r i))) :=
  h.done.append (h.active.filter _ (fun v ctx => (h.flags a Visit.i _ ctx v).use))

theorem ReadDock.remainingAt (h : ReadDock N s m r L) (a : Action) (x : Calc N s v) :
    Calc N s (fun i =>
      let p := (m i).decisionAt (r i) a
      nextRing p.cleared p.trial (v i)) := by
  have nil : Calc N s (fun i => ([]:List (V i))) := PT.const x.input .tip
  exact (Calc.ifThen (x.member (h.hand a).snd.fst) nil (h.playAt x a).snd).same
    (fun i => by simp [nextRing,Dock.decisionAt];rfl)

theorem ReadDock.endingList (h : ReadDock N s m r L) (a : Action) :
    Calc N s (fun i =>
      let p := (m i).decisionAt (r i) a
      (m i).stops p ((m i).flags p (r i))) := by
  apply (h.hand a).snd.snd.fst.map
  intro z v ctx
  have t := h.pull Visit.i ctx
  have fee := (t.amount v a).assigned (t.excess v a)
  have active := (v.member (t.servedLater a)).not
  exact (v.pair ((t.remainingAt a v).pair (fee.pair active).calc)).same (fun _ => by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    apply Bool.eq_iff_iff.mpr;simp)

theorem ReadDock.paidClock (h : ReadDock N s m r L) (a : Action) :
    Ready N s (fun i =>
      let p := (m i).decisionAt (r i) a
      (m i).slow p ((m i).flags p (r i))) :=
  (h.time.ratAdd (h.hand a).snd.snd.snd.snd.use).ratAdd (h.active.sumOn (h.elapse a))

end OnlineRTSP.Bit

