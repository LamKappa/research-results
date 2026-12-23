import Candidate.RealD24x000

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_24 : bandTest 2 band24=true :=
  band_known (z:=band24) (i:=2) check24x0 (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
