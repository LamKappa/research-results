import Candidate.PrimaryBaseline
import Candidate.OneTarget
import Candidate.ChildDebit
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
variable {s : Record16} {c0 : Cash} {gain : Halves} {act : Action} {q : Point}
  {f0 : Index→Rule} {b0 : Rule} {k k' : Index} {alpha0 : Rat} {forest : Bool} {card : Nat}
  {table0 : List Row} {read0 : Rat} {u0 : Test} {sel : Index → Bool}

theorem Licensed.all_paid (h : Licensed m r C) (law : Lawful m.requests m.order act) :
    Totalled m r act (m.firstCheck r act) := by
  cases act with
  | direct => exact h.no_action
  | child i b => exact h.child i b
  | bulk f q => exact h.bulk f q
  | keep w _ _ => exact h.keep law.2 w
  | mix w v n i q f => exact h.mix n i law.2.2.1 w v q f
  | measured _ q => exact h.measured law.1 q
  | front t _ j q f => exact h.front law.1 t j q f

theorem Licensed.issued (h : Licensed m r C) (law : Lawful m.requests m.order act)
    (pass : passes m.status (m.firstCheck r act)=true) :
    Issued (m.amounts r act) m.X m.status (m.trimmedTest r act) (actionHead act) :=
  h.printed law pass (h.all_paid law)

theorem record_cash (s : Record16) (p : Cash) (k : Index) (q : Rat) (f : Bool) :
    (billAt s p k (q,f,!f,true)).loss=
      (if f then graft k q else liveTrial k q).value s p := by
  cases f
  · rw [ite_eq_right (by decide : ¬false=true),liveTrial,fee_times,fee_feature]
    rfl
  · exact (install_value ..).symm

theorem head_now (s : Record16) (p : Cash) (k j : Index) (read q : Rat) (f : Bool) (t : List Row) :
    (billAt s p j (if j=k then (q,f,!f,true) else skip)).initial∈
      (perTest s p read t k j q f).heads := by
  apply List.mem_singleton.mpr
  by_cases e : j=k
  · subst j
    rw [ite_eq_left rfl,Lot.initial,ite_eq_left (by rfl),Lot.nominal,record_cash]
    simp only [Lot.before,Lot.bid,Lot.rate,billAt,ite_true];grind
  · rw [ite_eq_right e,(no_change ..).2.2,ite_eq_right (Ne.symm e),Rat.add_zero]

theorem Licensed.front_primary (h : Licensed m r C) {l : List Row} (q : Rat)
    (k j : Index) (f : Bool) (_a : k.val∈m.order) (b : j.val∈m.order) :
    (m.amounts r (.front l k j q f) (m.chair j)).initial∈
      (m.firstCheck r (.front l k j q f)).heads := by
  obtain ⟨u,_,p⟩ := h.at_observer b
  have seen : (m.trialRule (m.chair j) j (.front l k j q f)).2.2.1=true → j.val∈m.order :=
    fun _ => b
  have eq : m.trialRule (m.chair j) j (.front l k j q f) =
      (if j=k then (q,f,!f,true) else skip) := by
    by_cases e : j=k <;> simp [trialRule,e,skip]
  rw [h.primary_price u p _ seen,eq]
  exact head_now .. 

end OnlineRTSP.Advance.Dock

