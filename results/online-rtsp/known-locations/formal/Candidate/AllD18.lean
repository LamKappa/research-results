import Candidate.RealD18x000
import Candidate.RealD18x001
import Candidate.RealD18x002
import Candidate.RealD18x003
import Candidate.RealD18x004
import Candidate.RealD18x005
import Candidate.RealD18x006
import Candidate.RealD18x007

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_18 : bandTest 2 band18=true :=
  band_known (z:=band18) (i:=2) (add_cells check18x0 (add_cells check18x1 (add_cells check18x2 (add_cells check18x3 (add_cells check18x4 (add_cells check18x5 (add_cells check18x6 check18x7))))))) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
