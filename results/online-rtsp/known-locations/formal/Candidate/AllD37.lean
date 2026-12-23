import Candidate.RealD37x000

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem band_OK_37 : bandTest 3 band37=true :=
  band_known (z:=band37) (i:=3) check37x0 (by rfl)

end OnlineRTSP.Deterministic.Columns.Booklet
