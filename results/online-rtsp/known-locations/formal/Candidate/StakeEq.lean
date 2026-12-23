import Candidate.CashFixed
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {s : Option Index}

set_option maxHeartbeats 25000
theorem scope_fee (m : Dock V) (i : Index) (same : Drive.See r r' now)
    (known : m.due (some i)≤now) : (m.cashAt r).live i=(m.cashAt r').live i := by
  have e : m.due (some i)=m.reading (m.chair i) := rfl
  exact cash_fixed (m:=m) (i0:=i) same (e ▸ known)

theorem Licensed.fares (h : Licensed m r C) (i : Index) (mem : i.val∈m.order)
    (j : Index) (u : j.val∈heard i.val m.order) :
    m.due (some j)≤m.due (some i) := by
  rw [due,due]
  exact h.read_early (i:=j) (j:=i) mem u

end OnlineRTSP.Advance.Dock
