import Candidate.RealD35x000
import Candidate.RealD35x001
import Candidate.RealD35x002

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_35 : bandTest 3 band35=true :=
  band_known (z:=band35) (i:=3) (add_cells check35x0 (add_cells check35x1 check35x2)) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
