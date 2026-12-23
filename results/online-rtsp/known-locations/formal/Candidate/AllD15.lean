import Candidate.RealD15x000
import Candidate.RealD15x001

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_15 : bandTest 1 band15=true :=
  band_known (z:=band15) (i:=1) (add_cells check15x0 check15x1) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
