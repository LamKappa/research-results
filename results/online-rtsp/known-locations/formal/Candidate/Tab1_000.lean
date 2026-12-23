import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7 : p1_7.accept 1 ⟨⟨0,5120000000⟩,⟨0,327680000000⟩⟩=true :=
  by decide +kernel

end OnlineRTSP.Enclose.Scroll
