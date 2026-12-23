import Candidate.UntilVisible
import Candidate.Resolved
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem same_run (h : Licensed m r C) {D : Rat} (h' : Licensed m r' D)
    (f : Enclose.ClosedBook g) (closed : entireD=true)
    (pre : m.time≤now) (seen : Drive.See r r' now) :
    Drive.throughTime now (m.issue g r).2=Drive.throughTime now (m.issue g r').2 := by
  by_cases late : m.signal r≤now
  · have e := h.settled closed pre seen late
    have u := h'.selected_rule closed
    have q := h'.approved closed
    dsimp only at q
    rw [←e] at u q
    rw [issue,issue,←e]
    exact fixed_ride f h.toStarts (h.selected_rule closed) h'.toStarts u (h.approved closed) q seen
  · have a : now<m.signal r := by grind
    have b : now<m.signal r' := by
      by_cases k : m.signal r'≤now
      · have e := h'.triggered closed seen.reverse k
        have c : m.signal r'=m.signal r := by rw [signal,signal,e]
        rw [c] at k;contradiction
      · grind
    rw [Locked h closed pre a f,Locked h' closed pre b f]
    exact h.toCertified.reference_match h'.toCertified seen

end OnlineRTSP.Advance.Dock

