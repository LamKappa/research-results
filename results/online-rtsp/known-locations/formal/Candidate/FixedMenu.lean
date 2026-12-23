import Candidate.PricingSheet0
import Candidate.PricingSheet1
import Candidate.PricingSheet2
import Candidate.PricingSheet3
import Candidate.PricingSheet4
import Candidate.PricingSheet5
namespace OnlineRTSP.Enclose.Scroll

def frozen : Book
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | _ => row0

def tested := (List.range 6).all (fun i => (frozen i).accept i initialBox)

theorem complete (h : tested=true) : ClosedBook frozen := by
  intro i l
  exact List.all_eq_true.mp h i (List.mem_range.mpr l)

end OnlineRTSP.Enclose.Scroll
