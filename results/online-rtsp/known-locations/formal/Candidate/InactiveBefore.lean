import Candidate.Unreached
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Licensed.before_rate (h : Licensed m r C) (chosen : Lawful m.requests m.order act)
    (site : act.stop=some k) (absent : x≠m.chair k) :
    (m.instruction act x).1=0 ∧ (m.instruction act x).2.1=false := by
  cases e : m.indexed x with
  | none => simp [instruction,e]
  | some i =>
    have z : i≠k := by
      intro eq;subst i
      have p := (h.trigger_mem chosen site).1
      have memo := List.find?_some (show universe4.find? (fun u => decide (x∈m.idsOf u))=some k from e)
      have y : x∈m.idsOf k := of_decide_eq_true memo
      rw [h.singleton ((m.is_heard k).mp p).1] at y
      exact absent (List.mem_singleton.mp y)
    cases act <;> simp [Action.stop] at site
    all_goals subst k; simp [instruction,e,trialRule,z]

theorem Licensed.before_price (h : Licensed m r C) (q : Lawful m.requests m.order act)
    (site : act.stop=some k) (absent : x≠m.chair k) (v : x∈m.X) :
    let l := m.amounts r act x
    l.bid=0 ∧ l.capped=m.groups.residual x ∧ m.prepay r act x=([],m.rings x) := by
  obtain ⟨empty,off⟩ := h.before_rate q site absent
  have loss : (m.lineCharge r (m.instruction act x) x).loss=0 := by
    simp only [lineCharge,Lot.loss,premium,off,empty,Bool.false_eq_true,ite_false,
      show Refill.rate 0=0 by decide +kernel,Rat.zero_mul]
  have ready := paid_wait m r v (b:=m.instruction act x)
    (by rw [empty,loss,Rat.zero_mul];exact Rat.le_refl)
  intro l
  refine ⟨?_,?_,ready⟩
  · change (m.instruction act x).1*m.groups.residual x=0
    rw [empty,Rat.zero_mul]
  · change kept (m.groups.residual x) (m.instruction act x).1
      (m.lineCharge r (m.instruction act x) x).loss=_
    rw [empty,loss];unfold kept ideal;grind

end OnlineRTSP.Advance.Dock

