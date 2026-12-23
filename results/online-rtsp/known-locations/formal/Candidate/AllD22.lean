import Candidate.RealD22x000
import Candidate.RealD22x001
import Candidate.RealD22x002
import Candidate.RealD22x003
import Candidate.RealD22x004
import Candidate.RealD22x005
import Candidate.RealD22x006
import Candidate.RealD22x007

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_22 : bandTest 2 band22=true :=
  band_known (z:=band22) (i:=2) (add_cells check22x0 (add_cells check22x1 (add_cells check22x2 (add_cells check22x3 (add_cells check22x4 (add_cells check22x5 (add_cells check22x6 check22x7))))))) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
