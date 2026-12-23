import Candidate.RealD12x000
import Candidate.RealD12x001

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_12 : bandTest 1 band12=true :=
  band_known (z:=band12) (i:=1) (add_cells check12x0 check12x1) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
