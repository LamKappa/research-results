import Candidate.RealD14x000
import Candidate.RealD14x001
import Candidate.RealD14x002

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_14 : bandTest 1 band14=true :=
  band_known (z:=band14) (i:=1) (add_cells check14x0 (add_cells check14x1 check14x2)) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
