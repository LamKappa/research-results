import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7 : p5_7.accept 5 ⟨⟨0,5120000000⟩,⟨0,327680000000⟩⟩=true :=
  by decide +kernel

end OnlineRTSP.Enclose.Scroll
