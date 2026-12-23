import Candidate.SeenOnRoute
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {s : Option Index}

set_option maxHeartbeats 25000
theorem no_future_offer {R : Type} (s : Option Index) (l : List Action)
    (z : Record16) (off : Proposal R) (old fresh : Point) (c : Halves) (o : List Nat)
    (h : localCash (actualPrices off old) s=localCash (actualPrices off fresh) s ∧
        readStop o (actualPrices off old) s=readStop o (actualPrices off fresh) s) :
    trialHere z (actualPrices off old) c l o s=trialHere z (actualPrices off fresh) c l o s :=
  no_future (s:=s) l (actualPrices off old) (actualPrices off fresh) z c o rfl rfl h

theorem Licensed.trial_fixed (h : Licensed m r C) (same : Drive.See r r' now)
    (apt : s∈timetable m.order) (known : m.due s≤now) (l : List Action) :
    trialHere m.status (m.cashAt r) m.halvesAt l m.order s=
    trialHere m.status (m.cashAt r') m.halvesAt l m.order s :=
  no_future_offer s l m.status m.offer (m.live r) (m.live r') m.halvesAt m.order (h.local_equiv same apt known)

end OnlineRTSP.Advance.Dock

