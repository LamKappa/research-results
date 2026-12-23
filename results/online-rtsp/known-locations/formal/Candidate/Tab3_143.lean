import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_18219 : p3_18219.accept 3 ⟨⟨143360000000,153600000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18236 : p3_18236.accept 3 ⟨⟨153600000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18219_18243 : f3_18219_18243.accept 3 ⟨⟨143360000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18219 done_p3_18236 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
