import Candidate.RealD13x000
import Candidate.RealD13x001
import Candidate.RealD13x002

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_13 : bandTest 1 band13=true :=
  band_known (z:=band13) (i:=1) (add_cells check13x0 (add_cells check13x1 check13x2)) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
