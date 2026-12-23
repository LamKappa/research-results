import Candidate.RemainderTape
import Candidate.DriveBoard
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

variable {tag : ∀ i,V i→Bool}

theorem ReadDock.elapse (h : ReadDock N s m r L) (a : Action) :
    Apply N s (fun i => Advance.elapsed ((m i).amounts (r i) a) ((m i).overhead ((m i).decisionAt (r i) a))) := by
  intro J z p y ctx x
  have k := h.pull p ctx
  exact ((k.amount x a).bid.ratAdd (k.excess x a)).calc

theorem ReadDock.tasks (h : ReadDock N s m r L) (a : Action) (t : Apply N s tag) :
    Apply N s (fun i => (m i).before ((m i).decisionAt (r i) a) (tag i)) := by
  intro J z p y ctx x
  have k := h.pull p ctx
  have v := (x.member k.done).not
  have t0 := (t p _ ctx x).use
  have empty : Calc (fun j => N (p j)) z (fun j => ([]:List (V (p j)))) :=
    PT.const ctx.input .tip
  have seen := x.member (k.hand a).snd.fst
  have all := (Calc.ifThen (x.member k.done) empty x.singleton).append (k.ring x)
  have some0 := (Calc.ifThen (t0.and v) x.singleton empty).append (k.playAt x a).fst
  have jobs := Calc.ifThen seen all some0
  apply (jobs.pair (h.elapse a p y ctx x)).same
  intro j
  simp only [Dock.before,beforeWork,Dock.decisionAt,finishable,Advance.transfer,decide_eq_true_eq]
  simp
  rfl

theorem ReadDock.reached (h : ReadDock N s m r L) (a : Action) (x : Calc N s v) :
    Ready N s (fun i => (m i).visitedAt ((m i).decisionAt (r i) a) (v i)) := by
  have blank : Apply N s (fun i (_ : V i) => false) :=
    fun ⦃_ _⦄ _ _ ctx _ => (ctx.const false).calc
  exact h.raw.vertices.arrivals h.raw.metric (h.tasks a blank) h.root h.time
    (((h.hand a).fst.atPlace x).fst) x

theorem ReadDock.flags (h : ReadDock N s m r L) (a : Action) :
    Apply N s (fun i => (m i).flags ((m i).decisionAt (r i) a) (r i)) := by
  intro J z p y ctx x
  have k := h.pull p ctx
  have avail := (k.days.atArg x).use.ratLe (k.reached a x)
  have owned := x.member (k.hand a).fst
  exact (owned.and ((k.ring x).empty.and avail)).calc.same (fun j => by
    apply Bool.eq_iff_iff.mpr;simp [Dock.flags];intro _ _;rfl)

theorem ReadDock.opening (h : ReadDock N s m r L) (a : Action) :
    Calc N s (fun i =>
      let z := (m i).decisionAt (r i) a
      ((m i).preRun z ((m i).flags z (r i))).2) :=
  h.raw.vertices.emitColumn h.raw.metric (h.tasks a (h.flags a)) h.root
    (h.hand a).snd.snd.snd.fst h.time (h.hand a).fst

end OnlineRTSP.Bit

