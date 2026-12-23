import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_2462 : p5_2462.accept 5 ⟨⟨10240000000,12800000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2471 : p5_2471.accept 5 ⟨⟨12800000000,15360000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2486 : p5_2486.accept 5 ⟨⟨12800000000,15360000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2471_2497 : f5_2471_2497.accept 5 ⟨⟨12800000000,15360000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2471 done_p5_2486 (by decide +kernel)
theorem done_f5_2462_2497 : f5_2462_2497.accept 5 ⟨⟨10240000000,15360000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_2462 done_f5_2471_2497 (by decide +kernel)
theorem done_p5_2501 : p5_2501.accept 5 ⟨⟨10240000000,12800000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2510 : p5_2510.accept 5 ⟨⟨12800000000,15360000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2525 : p5_2525.accept 5 ⟨⟨12800000000,15360000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2510_2534 : f5_2510_2534.accept 5 ⟨⟨12800000000,15360000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2510 done_p5_2525 (by decide +kernel)
theorem done_f5_2501_2534 : f5_2501_2534.accept 5 ⟨⟨10240000000,15360000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_2501 done_f5_2510_2534 (by decide +kernel)
theorem done_f5_2462_2534 : f5_2462_2534.accept 5 ⟨⟨10240000000,15360000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2462_2497 done_f5_2501_2534 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
