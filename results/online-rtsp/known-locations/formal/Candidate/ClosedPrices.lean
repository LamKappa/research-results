import Candidate.FixedMenu
import Candidate.Seal0
import Candidate.Seal1
import Candidate.Seal2
import Candidate.Seal3
import Candidate.Seal4
import Candidate.Seal5
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem verifiedBook : ClosedBook frozen := by
  intro i lt
  match i with
  | 0 => exact agreed0
  | 1 => exact agreed1
  | 2 => exact agreed2
  | 3 => exact agreed3
  | 4 => exact agreed4
  | 5 => exact agreed5
  | _+6 => omega

theorem ready {p h X w : Rat} (s : Listing.Situation p h X w) :
    Result frozen (select frozen p h X w) p h X w := decided verifiedBook s

end OnlineRTSP.Enclose.Scroll
