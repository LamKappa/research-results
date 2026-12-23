import Candidate.RealD09x000

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_9 : bandTest 1 band9=true :=
  band_known (z:=band9) (i:=1) check9x0 (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
