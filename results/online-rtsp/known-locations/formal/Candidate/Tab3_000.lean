import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7 : p3_7.accept 3 ⟨⟨0,5120000000⟩,⟨0,327680000000⟩⟩=true :=
  by decide +kernel

end OnlineRTSP.Enclose.Scroll
