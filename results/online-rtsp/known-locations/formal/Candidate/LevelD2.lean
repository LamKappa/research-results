import Candidate.AllD18
import Candidate.AllD19
import Candidate.AllD20
import Candidate.AllD21
import Candidate.AllD22
import Candidate.AllD23
import Candidate.AllD24
import Candidate.FinalRoot25
import Candidate.AllD26

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

theorem verified_level2 : (bands 2).all (bandTest 2)=true := by
  change (bandTest 2 band18 && (bandTest 2 band19 && (bandTest 2 band20 && (bandTest 2 band21 && (bandTest 2 band22 && (bandTest 2 band23 && (bandTest 2 band24 && (bandTest 2 band25 && (bandTest 2 band26 && true)))))))))=true
  rw [band_OK_18,band_OK_19,band_OK_20,band_OK_21,band_OK_22,band_OK_23,band_OK_24,Ex25.complete,band_OK_26];rfl

end OnlineRTSP.Deterministic.Columns.Booklet
