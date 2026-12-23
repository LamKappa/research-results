import Candidate.MeaningD
import Candidate.ClosedPrices
import Candidate.ExactDWindows

namespace OnlineRTSP

def selectedD : Policy 0 := Controller.completeD Geo.layers Enclose.Scroll.frozen

theorem execution219 : DeterministicRun selectedD :=
  checked_run Enclose.Scroll.verifiedBook Deterministic.Columns.Booklet.all_real_numbers

theorem closed219 : DeterministicTheorem := deterministic_of_run execution219

end OnlineRTSP

