import Candidate.PrimaryGroups
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

def trimmedTest (m : Dock V) (r : V→Rat) (act : Action) :=
  let t := m.firstCheck r act
  let a := m.retired r act
  netTest t a (t.heads++closedShift t a)

theorem Licensed.printed (h : Licensed m r C) (a : Lawful m.requests m.order act)
    (b : passes m.status (m.firstCheck r act)=true)
    (c : Totalled m r act (m.firstCheck r act)) :
    Issued (m.amounts r act) m.X m.status (m.trimmedTest r act) (actionHead act) := by
  have ok := h.total_charge a b c
  apply ok.finalize
  intro x hit
  rcases List.mem_append.mp hit with v|v
  · exact ⟨x,v,by have := ok.refunded;grind⟩
  · obtain ⟨y,member,rfl⟩ := List.mem_map.mp v
    exact ⟨y,member,by grind⟩

def Primary (m : Dock V) (r : V→Rat) (act : Action) :=
  (∃ x∈m.groups.clients,(m.amounts r act x).listed=true) ∧
    ∀ x∈m.groups.clients,(m.amounts r act x).listed=true →
      (m.amounts r act x).initial∈(m.firstCheck r act).heads

theorem Licensed.prior (h : Licensed m r C) (q : Lawful m.requests m.order act)
    (s : Primary m r act) (line : List V) : FirstBill (m.amounts r act) m.X line (m.trimmedTest r act) := by
  obtain ⟨⟨x,g,a⟩,all⟩ := s
  by_cases v : x∈m.X
  · refine .inr (.inr ⟨⟨x,v,a⟩,?_⟩)
    intro y _ ky
    have u : y∈m.groups.clients := by
      by_cases yes : y∈m.groups.clients
      · exact yes
      · rw [h.off_grid yes act] at ky;contradiction
    exact List.mem_append_left _ (all y u ky)
  · have e : x∈m.excluded := List.mem_filter.mpr ⟨g,decide_eq_true v⟩
    have cap : (m.amounts r act x).loss≤m.retired r act := individual
      (f:=fun z => (m.amounts r act z).loss) e
      (fun _ k => (h.dead_charge (of_decide_eq_true (List.mem_filter.mp k).2) q).1)
    have eq := (h.dead_charge v q).2.2
    apply Or.inl
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨_,all x g a,by grind⟩

end OnlineRTSP.Advance.Dock

