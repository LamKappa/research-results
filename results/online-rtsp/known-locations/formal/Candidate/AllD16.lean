import Candidate.RealD16x000

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_16 : bandTest 1 band16=true :=
  band_known (z:=band16) (i:=1) check16x0 (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
