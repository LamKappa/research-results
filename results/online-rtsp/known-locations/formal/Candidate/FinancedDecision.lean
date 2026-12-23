import Candidate.Elected
import Candidate.PhysicalObservers
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Licensed.extra_valid (h : Licensed m r C) (closed : entireD=true) :
    supportedDelay m.d m.pool m.seeds m.late m.o r m.time m.done m.left
      m.launch m.offer m.delay (m.decision r).test.entry := by
  obtain ⟨_,law,_,_⟩ := h.chosen closed
  have seen := h.depot_fails closed
  unfold decision
  generalize e : m.pick r=z at law seen ⊢
  intro x test
  change (m.firstCheck r z).entry=Entry.front x at test
  cases z with
  | front l i j q f =>
    let xs := heard i.val m.order
    have p : xs⊆m.order := (heard_prefix ..).subset
    refine ⟨seen (by simp [Action.stop]),m.places xs,m.reading,m.realized r,h.visited p,?_⟩
    rw [h.measured_sum p]
    exact (Entry.front.inj test).symm
  | direct | keep | bulk | child | measured | mix =>
    change Entry.back=Entry.front x at test
    contradiction

theorem Licensed.selected_rule (h : Licensed m r C) (closed : entireD=true) :
    Funded m r (m.decision r) := by
  obtain ⟨_,law,passed,_⟩ := h.chosen closed
  exact ⟨h.opened law,h.work law,h.issued law passed,h.kickoff law,h.extra_valid closed⟩

end OnlineRTSP.Advance.Dock

