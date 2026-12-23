import Candidate.RealD36x000

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_36 : bandTest 3 band36=true :=
  band_known (z:=band36) (i:=3) check36x0 (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
