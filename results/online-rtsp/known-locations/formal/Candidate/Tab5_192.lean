import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24410 : p5_24410.accept 5 ⟨⟨122880000000,143360000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24421 : p5_24421.accept 5 ⟨⟨122880000000,133120000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24438 : p5_24438.accept 5 ⟨⟨122880000000,133120000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24421_24453 : f5_24421_24453.accept 5 ⟨⟨122880000000,133120000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24421 done_p5_24438 (by decide +kernel)
theorem done_p5_24454 : p5_24454.accept 5 ⟨⟨133120000000,143360000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24421_24454 : f5_24421_24454.accept 5 ⟨⟨122880000000,143360000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24421_24453 done_p5_24454 (by decide +kernel)
theorem done_f5_24410_24454 : f5_24410_24454.accept 5 ⟨⟨122880000000,143360000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24410 done_f5_24421_24454 (by decide +kernel)
theorem done_p5_24455 : p5_24455.accept 5 ⟨⟨143360000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24410_24455 : f5_24410_24455.accept 5 ⟨⟨122880000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24410_24454 done_p5_24455 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
