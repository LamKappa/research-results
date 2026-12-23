import Candidate.Licensed
import Candidate.BoundQuay
namespace OnlineRTSP.Controller
open Network Geo Deterministic
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {m : MapData n}

theorem legal_choice (v : UnitInput m J) (sm : m.routeCost≤45/100) (no : m.ready J r=false) :
    Advance.Dock.Licensed (quay m J r) (reveal r) (OPT m.data r) := by
  obtain ⟨x,y⟩ := MapData.four_leaves v sm
  exact ⟨actual_dock v sm no,sm,y,m.leaf.2,x⟩

theorem feasible_choice (v : UnitInput m J) (sm : m.routeCost≤45/100) (no : m.ready J r=false)
    {g : Enclose.Book} (f : Enclose.ClosedBook g)
    {a : Advance.Decision (Site n)} {tag : Site n→Bool}
    (funded : Advance.Dock.Funded (quay m J r) (reveal r) a)
    (placed : Advance.Dock.Positioned (quay m J r) a tag (reveal r)) :
    m.ride J r ((quay m J r).execute g a tag (reveal r)) :=
  funded.finished (return_start v sm no) f (dated_opt m.data r) placed

end OnlineRTSP.Controller

