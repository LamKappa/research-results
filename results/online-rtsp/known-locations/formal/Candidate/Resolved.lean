import Candidate.BookHistory
import Candidate.StableDecision
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {act : Action}

set_option maxHeartbeats 38000
theorem observed_offer {R : Type} (z : Record16) (p : Proposal R) (f g : Point)
    (c : Halves) (o : List Nat) (a : Action)
    (k : localCash (actualPrices p f) a.stop=localCash (actualPrices p g) a.stop ∧
      readStop o (actualPrices p f) a.stop=readStop o (actualPrices p g) a.stop) :
    a.quote z (actualPrices p f) c (readStop o (actualPrices p f) a.stop)=
    a.quote z (actualPrices p g) c (readStop o (actualPrices p g) a.stop) := by
  apply Action.observable z (actualPrices p f) (actualPrices p g) c rfl rfl
  intro i v
  rw [v] at k ⊢
  exact k

theorem Licensed.scheduled (h : Licensed m r C) (law : Lawful m.requests m.order act) :
    act.stop∈timetable m.order := by
  cases e : act.stop with
  | none => exact .head _
  | some i =>
    have m0 := (h.trigger_mem law e).1
    have q : ix i.val=i := Fin.ext (ix_ok i.isLt)
    exact .tail _ (List.mem_map.mpr ⟨i.val,m0,congrArg some q⟩)

theorem Licensed.agrees (h : Licensed m r C) (law : Lawful m.requests m.order act)
    (same : Drive.See r r' now) (base : m.time≤now) (known : m.due act.stop≤now) :
    m.decisionAt r act=m.decisionAt r' act := by
  have instant (x : V) (p : (m.instruction act x).2.2.1=true) : m.reading x≤now := by
    rw [h.measured_at law p];exact known
  have k : m.firstCheck r act=m.firstCheck r' act := by
    exact observed_offer m.status m.offer (m.live r) (m.live r') m.halvesAt m.order act
      (h.local_equiv same (h.scheduled law) known)
  have f : m.prepay r act=m.prepay r' act := funext fun x => align_trial same base (instant x)
  have q : m.amounts r act=m.amounts r' act := funext fun x => (use_same same base (instant x)).1
  simp only [decisionAt,trimmedTest,retired,k,q,f]

theorem Licensed.settled (h : Licensed m r C) (closed : entireD=true)
    (pre : m.time≤now) (same : Drive.See r r' now) (e : m.signal r≤now) :
    m.decision r=m.decision r' := by
  unfold decision
  rw [←h.triggered closed same e]
  exact h.agrees (h.chosen closed).2.1 same pre e

end OnlineRTSP.Advance.Dock

