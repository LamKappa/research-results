import Candidate.RealD34x000
import Candidate.RealD34x001
import Candidate.RealD34x002
import Candidate.RealD34x003
import Candidate.RealD34x004
import Candidate.RealD34x005
import Candidate.RealD34x006
import Candidate.RealD34x007

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_34 : bandTest 3 band34=true :=
  band_known (z:=band34) (i:=3) (add_cells check34x0 (add_cells check34x1 (add_cells check34x2 (add_cells check34x3 (add_cells check34x4 (add_cells check34x5 (add_cells check34x6 check34x7))))))) (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
