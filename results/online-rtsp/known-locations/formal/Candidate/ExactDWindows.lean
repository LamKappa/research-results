import Candidate.LevelD1
import Candidate.LevelD2
import Candidate.LevelD3
import Candidate.FirstDistrict

namespace OnlineRTSP.Deterministic.Columns.Booklet
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

theorem all_real_numbers : entireD=true :=
  true_coverage no_heavy verified_level1 verified_level2 verified_level3

end OnlineRTSP.Deterministic.Columns.Booklet
