import Candidate.RealD10x000

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_10 : bandTest 1 band10=true :=
  band_known (z:=band10) (i:=1) check10x0 (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
