import Candidate.Style
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {act : Action} {q : Rat} {k : Index} {b : Rule}

theorem code_value (i : Nat) : codeOf (Route.fraction i)=i := by
  have e : 40*Route.fraction i=(i:Rat) := by unfold Route.fraction;grind
  rw [codeOf,e,←Rat.intCast_natCast,Rat.floor_intCast];rfl

theorem legal_code (v : LegalRate q) (l : 0<q) (u : q<1) :
    codeOf q∈Route.shares ∧ q=Route.fraction (codeOf q) := by
  obtain ⟨k,s,rfl⟩ := v.intermediate l u
  rw [code_value];exact ⟨s,rfl⟩

def Well (b : Rule) := LegalRate b.1 ∧ (b.2.1=true → b.2.2.1=false)

theorem proper_rule (h : Lawful m.requests m.order act) (k : Index) (x : V) :
    Well (m.trialRule x k act) := by
  cases act with
  | direct => exact ⟨LegalRate.zero,by simp [trialRule]⟩
  | child j b =>
    simp only [Well,trialRule,Bool.false_eq_true,false_implies,and_true]
    split
    · exact LegalRate.one
    · exact LegalRate.zero
  | bulk f q => exact ⟨h k,fun _ => rfl⟩
  | keep w c q => exact ⟨h.1 k,fun _ => rfl⟩
  | mix wide refined n i q f =>
    refine ⟨?_,fun _ => rfl⟩
    simp only [trialRule]
    split
    · exact h.2.2.2.1
    split
    · exact LegalRate.zero
    · exact LegalRate.one
  | measured i q =>
    refine ⟨?_,by simp [trialRule]⟩
    simp only [trialRule]
    split
    · exact h.2.1
    · exact LegalRate.zero
  | front t i j q f =>
    refine ⟨?_,by simp [trialRule];grind⟩
    simp only [trialRule]
    split
    · exact h.2.2.1
    · exact LegalRate.zero

theorem applicable (h : Lawful m.requests m.order act) (v : V) : Well (m.instruction act v) := by
  unfold instruction
  cases m.indexed v with
  | none => exact ⟨LegalRate.zero,by simp⟩
  | some i => exact proper_rule h i v

theorem Certified.balance_price (h : Certified m r C) (x : V) :
    0≤m.groups.mu x/2+m.tariff.old x ∧
    0≤3/2*m.groups.mu x-m.groups.residual x+m.tariff.reserve x := by
  have p : 0≤m.tariff.reserve x := h.early.pick.caps.held_nonneg _
  have q : 0≤m.tariff.old x := h.early.pick.caps.old_nonneg _
  have a := h.book.mu_nonneg x
  have c := h.book.shortened x
  grind

theorem Certified.price_nonnegative (h : Certified m r C) (x : V) (k : Well b) (v : x∈m.X) :
    0≤(m.lineCharge r b x).loss := by
  obtain ⟨p,q⟩ := k.1.bounds
  dsimp only [lineCharge,Lot.loss,premium]
  split
  · rename_i a
    rw [ite_eq_right (by rw [k.2 a];decide)]
    exact (by
      have u := Rat.mul_nonneg p (h.balance_price x).1
      have t := Rat.mul_nonneg (show 0≤1-b.1 by grind) (h.balance_price x).2
      grind)
  · have c : 0≤m.tariff.old x := h.early.pick.caps.old_nonneg _
    have vr := (h.toStarts.here v).measured m.d r (m.reading x)
    exact Rat.mul_nonneg (Refill.bounds p q).1 (by unfold realized;split <;> grind)

end OnlineRTSP.Advance.Dock

