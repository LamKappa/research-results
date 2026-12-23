import Candidate.RealD11x000

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_11 : bandTest 1 band11=true :=
  band_known (z:=band11) (i:=1) check11x0 (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
