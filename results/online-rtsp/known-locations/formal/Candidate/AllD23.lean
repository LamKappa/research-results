import Candidate.RealD23x000
import Candidate.RealD23x001

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_23 : bandTest 2 band23=true :=
  band_known (z:=band23) (i:=2) (add_cells check23x0 check23x1) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
