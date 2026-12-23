import Candidate.BranchStage
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

open Listing HeadRule

omit fv in
theorem ReadDock.lawful (h : ReadDock N s m r L) (closed : entireD=true)
    (a : Action) (same : ∀ i,(m i).pick (r i)=a) :
    ∀ i, let b := (m i).decisionAt (r i) a
    Admissible (m i).pool (m i).parts ((m i).stops b ((m i).flags b (r i))) := by
  intro i;obtain ⟨_,t⟩ := h.valid i
  rw [←same i]
  exact ((t.selected_rule closed).stations t.toStarts _).ok

theorem ReadDock.completed (h : ReadDock N s m r L) (closed : entireD=true) (book : Enclose.ClosedBook g)
    (a : Action) (same : ∀ i,(m i).pick (r i)=a) :
    Calc N s (fun i =>
      let d := (m i).decisionAt (r i) a
      ((m i).ending g d ((m i).flags d (r i)) (r i)).2) := by
  have strict : ∀ i x y,(m i).d.d x y=0 → x=y :=
    fun i => by obtain ⟨_,t⟩ := h.valid i;exact t.strict
  have e := h.raw.vertices.wholeEnding h.raw.metric h.days h.root (h.hand a).snd.snd.snd.fst
    (h.endingList a) (h.paidClock a) (h.cashTime a) (h.time.const (actionHead a))
    (parts:=fun i => (m i).parts) (h.lawful closed a same) strict book h.alternates L
  exact e.snd.same (fun i => by dsimp only [Dock.ending];rw [h.fixed i];rfl)

theorem ReadDock.funded (h : ReadDock N s m r L) (closed : entireD=true) (book : Enclose.ClosedBook g) :
    Calc N s (fun i => ((m i).issue g (r i)).2) := by
  apply h.selected.byValue
  intro J p a same
  have v := h.pre p
  have run := (v.opening a).append (v.completed closed book a same)
  apply PT.same run
  intro j
  dsimp only [Dock.issue,Dock.decision]
  rw [same]
  rfl

end OnlineRTSP.Bit

