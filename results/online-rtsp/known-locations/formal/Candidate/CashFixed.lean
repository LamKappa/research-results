import Candidate.ReceptionTime
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {i0 j0 : Index} {s : Option Index}

set_option maxHeartbeats 48000
theorem live_same (same : Drive.See r r' now) (v : m.reading x≤now) :
    m.realized r x=m.realized r' x := by
  rw [realized,realized,Refill.quoted_same (same.earlier v)]

theorem cash_fixed (same : Drive.See r r' now)
    (v : m.reading (m.chair i0)≤now) :
    (m.cashAt r).live i0=(m.cashAt r').live i0 := by
  change m.live r i0=m.live r' i0
  rw [live,live,live_same (m:=m) (x:=m.chair i0) same v]

end OnlineRTSP.Advance.Dock
