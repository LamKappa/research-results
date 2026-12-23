import Candidate.AllD09
import Candidate.AllD10
import Candidate.AllD11
import Candidate.AllD12
import Candidate.AllD13
import Candidate.AllD14
import Candidate.AllD15
import Candidate.AllD16
import Candidate.FinalRoot17

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

theorem verified_level1 : (bands 1).all (bandTest 1)=true := by
  change (bandTest 1 band9 && (bandTest 1 band10 && (bandTest 1 band11 && (bandTest 1 band12 && (bandTest 1 band13 && (bandTest 1 band14 && (bandTest 1 band15 && (bandTest 1 band16 && (bandTest 1 band17 && true)))))))))=true
  rw [band_OK_9,band_OK_10,band_OK_11,band_OK_12,band_OK_13,band_OK_14,band_OK_15,band_OK_16,Ex17.complete];rfl

end OnlineRTSP.Deterministic.Columns.Booklet
