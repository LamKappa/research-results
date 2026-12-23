import Candidate.StakeEq
import Candidate.MenuEquiv
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {s : Option Index}

set_option maxHeartbeats 25000
theorem Licensed.local_equiv (h : Licensed m r C) (same : Drive.See r r' now)
    (apt : s∈timetable m.order) (known : m.due s≤now) :
    localCash (m.cashAt r) s=localCash (m.cashAt r') s ∧
    readStop m.order (m.cashAt r) s=readStop m.order (m.cashAt r') s := by
  exact agree_all m.due now m.requests m.order (m.cashAt r) (m.cashAt r')
    h.scoped.1 h.toStarts.attend (fun i => scope_fee m i same) h.fares apt known

end OnlineRTSP.Advance.Dock
