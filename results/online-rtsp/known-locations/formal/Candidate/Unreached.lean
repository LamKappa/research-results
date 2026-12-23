import Candidate.AdvanceOrder
import Candidate.FinancedDecision
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Licensed.trigger_mem (h : Licensed m r C)
    (law : Lawful m.requests m.order act) (e : act.stop=some k) :
    k.val∈m.order ∧ m.chair k∈(m.hand act).1 := by
  cases act with
  | measured i q =>
    obtain rfl := Option.some.inj e
    exact ⟨law.1,(h.at_observer law.1).2.1⟩
  | front l i j q f =>
    obtain rfl := Option.some.inj e
    exact ⟨law.1,h.toStarts.both law.1 law.2.1⟩
  | direct | child | bulk | keep | mix => contradiction

theorem Licensed.not_visited (h : Licensed m r C)
    (law : Lawful m.requests m.order act) (off : x∉(m.hand act).1) :
    (m.instruction act x).2.2.1=false ∧ (x∉m.P ∨ (m.instruction act x).1=0) := by
  cases k : m.indexed x with
  | none => simp [instruction,k]
  | some i =>
    have tell : act.stop≠some i := by
      intro e
      obtain ⟨p,q⟩ := h.trigger_mem law e
      have e1 := List.find?_some (show universe4.find? (fun j => decide (x∈m.idsOf j))=some i from k)
      have hit : x∈m.idsOf i := of_decide_eq_true e1
      rw [h.singleton ((m.is_heard i).mp p).1] at hit
      obtain rfl := List.mem_singleton.mp hit
      exact off q
    cases act <;>
      simp [Action.stop,instruction,k,hand,pivotOf,trialRule] at tell off ⊢ <;> grind

theorem Certified.missing (h : Certified m r C) (a : x∈m.X) (q : Well b)
    (off : b.2.2.1=false) (why : x∉m.P ∨ b.1=0) :
    m.outing r b x=([],m.rings x) := by
  have v := h.agreement a q
  have valid : Terms (m.groups.residual x) b.1 (m.lineCharge r b x).loss := v
  apply paid_wait m r a
  rcases why with p|p
  · have fixed := (h.old_off p).1
    by_cases z : b.2.1=true
    · have s : 0≤3/2*m.groups.mu x-m.groups.residual x+m.tariff.reserve x := (h.balance_price x).2
      apply no_leg valid (h.book.shortened x) s
      simp only [lineCharge,Lot.loss,premium,off,z,ite_true,Bool.false_eq_true,ite_false,fixed]
      exact Rat.le_refl
    · apply not_on_path valid fixed
      simp only [lineCharge,Lot.loss,premium,off,ite_eq_right z,Bool.false_eq_true,ite_false]
      exact Rat.le_refl
  · rw [p,Rat.zero_mul];exact valid.cost

theorem Licensed.unpaid (h : Licensed m r C) (law : Lawful m.requests m.order act)
    (a : x∈m.X) (off : x∉(m.hand act).1) :
    m.prepay r act x=([],m.rings x) := by
  obtain ⟨v,w⟩ := h.not_visited law off
  exact h.missing a (applicable law x) v w

end OnlineRTSP.Advance.Dock

