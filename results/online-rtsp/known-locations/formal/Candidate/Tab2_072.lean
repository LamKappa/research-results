import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8318 : p2_8318.accept 2 ⟨⟨122880000000,128000000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8334 : p2_8334.accept 2 ⟨⟨128000000000,133120000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8318_8351 : f2_8318_8351.accept 2 ⟨⟨122880000000,133120000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8318 done_p2_8334 (by decide +kernel)
theorem done_p2_8356 : p2_8356.accept 2 ⟨⟨122880000000,128000000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8376 : p2_8376.accept 2 ⟨⟨128000000000,133120000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8356_8388 : f2_8356_8388.accept 2 ⟨⟨122880000000,133120000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8356 done_p2_8376 (by decide +kernel)
theorem done_f2_8318_8388 : f2_8318_8388.accept 2 ⟨⟨122880000000,133120000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8318_8351 done_f2_8356_8388 (by decide +kernel)
theorem done_p2_8393 : p2_8393.accept 2 ⟨⟨133120000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8318_8407 : f2_8318_8407.accept 2 ⟨⟨122880000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8318_8388 done_p2_8393 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
