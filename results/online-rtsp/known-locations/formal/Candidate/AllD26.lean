import Candidate.RealD26x000

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_26 : bandTest 2 band26=true :=
  band_known (z:=band26) (i:=2) check26x0 (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
