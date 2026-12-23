import Candidate.FourLabels
import Candidate.ActiveTrial
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Certified.zero_mass (h : Certified m r C) (e : x∉m.groups.clients) :
    m.groups.residual x=0 ∧ m.tariff.old x=0 ∧ m.tariff.reserve x=0 := by
  by_cases v : x∈m.X
  · have p := Geo.active_subset m.d m.pool m.seeds m.late m.o m.done v
    have k : ¬0<m.groups.mu x := fun yes => e (List.mem_filter.mpr ⟨p,decide_eq_true yes⟩)
    have nn := h.book.residual_nonneg x
    have le := h.book.shortened x
    have eq : m.groups.residual x=0 := by grind
    have ⟨a,b⟩ := tariff_length m r v
    have z : (m.menu r x).trip=0 := b.trans (a.symm.trans eq)
    exact ⟨eq,h.early.clear x v z⟩
  · refine ⟨?_,Geo.missing_quota h.early.pick.orders v⟩
    rw [residual_eq];simp [Geo.residueAt,v]

theorem Certified.omitted (h : Certified m r C) (e : x∉m.X) :
    m.groups.residual x=0 ∧ m.tariff.old x=0 ∧ m.tariff.reserve x=0 ∧ m.realized r x=0 := by
  obtain ⟨p,q⟩ := Geo.missing_quota h.early.pick.orders e
  have z : 0≤Refill.quote m.d m.pool x (m.rings x) r (m.reading x) :=
    Price.nonnegative h.all (h.metric.nd.filter _) _
  have a : m.tariff.old x=0 := p
  refine ⟨?_,a,q,?_⟩
  · rw [residual_eq];simp [Geo.residueAt,e]
  · rw [realized,a];grind

theorem Certified.off_grid (h : Certified m r C) (e : x∉m.groups.clients)
    (act : Action) :
    m.amounts r act x=(0,0,0,false) := by
  have a := h.zero_mass e
  simp only [amounts,h.no_ticket e act,lineCharge,premium,Bool.false_eq_true,ite_false,
    a.1,a.2.1,Rat.mul_zero]

theorem rule_flag (law : Lawful m.requests m.order act) (x : V)
    (e : (m.instruction act x).2.1=true) : (m.instruction act x).2.2.2=true := by
  cases z : m.indexed x with
  | none => simp [instruction,z] at e
  | some k =>
    cases act <;> simp [instruction,z,trialRule,Lawful,inner] at e law ⊢ <;> grind

theorem Certified.dead_charge (h : Certified m r C) (e : x∉m.X)
    (law : Lawful m.requests m.order act) :
    let f := m.amounts r act x
    0≤f.loss ∧ f.bid=0 ∧ f.initial=f.loss := by
  obtain ⟨v,p,q,y⟩ := h.omitted e
  have k := (applicable law x).1.bounds.1
  have lo := h.book.mu_nonneg x
  have term := Rat.mul_nonneg k lo
  have max0 := Rat.mul_nonneg (show 0≤1-(m.instruction act x).1 by
    have := (applicable law x).1.bounds.2;grind) lo
  have i := rule_flag law x
  dsimp only [amounts,lineCharge,Lot.loss,Lot.bid,Lot.initial,Lot.full,Lot.before,Lot.rate,
    Lot.listed,ideal,premium]
  rw [v,p,q,y]
  simp only [ite_self,Rat.mul_zero,Rat.add_zero]
  by_cases e1 : (m.instruction act x).2.1=true
  · rw [ite_eq_left e1,ite_eq_left (i e1)];grind
  · simp only [ite_eq_right e1];split <;> grind

end OnlineRTSP.Advance.Dock

