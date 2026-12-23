import Candidate.AllD27
import Candidate.AllD28
import Candidate.AllD29
import Candidate.AllD30
import Candidate.AllD31
import Candidate.AllD32
import Candidate.AllD33
import Candidate.AllD34
import Candidate.AllD35
import Candidate.AllD36
import Candidate.AllD37

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

theorem verified_level3 : (bands 3).all (bandTest 3)=true := by
  change (bandTest 3 band27 && (bandTest 3 band28 && (bandTest 3 band29 && (bandTest 3 band30 && (bandTest 3 band31 && (bandTest 3 band32 && (bandTest 3 band33 && (bandTest 3 band34 && (bandTest 3 band35 && (bandTest 3 band36 && (bandTest 3 band37 && true)))))))))))=true
  rw [band_OK_27,band_OK_28,band_OK_29,band_OK_30,band_OK_31,band_OK_32,band_OK_33,band_OK_34,band_OK_35,band_OK_36,band_OK_37];rfl

end OnlineRTSP.Deterministic.Columns.Booklet
