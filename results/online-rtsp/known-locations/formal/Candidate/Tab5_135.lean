import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17300 : p5_17300.accept 5 ⟨⟨61440000000,66560000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17315 : p5_17315.accept 5 ⟨⟨61440000000,66560000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17300_17326 : f5_17300_17326.accept 5 ⟨⟨61440000000,66560000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17300 done_p5_17315 (by decide +kernel)
theorem done_p5_17331 : p5_17331.accept 5 ⟨⟨66560000000,71680000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17346 : p5_17346.accept 5 ⟨⟨66560000000,71680000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17331_17357 : f5_17331_17357.accept 5 ⟨⟨66560000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17331 done_p5_17346 (by decide +kernel)
theorem done_f5_17300_17357 : f5_17300_17357.accept 5 ⟨⟨61440000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17300_17326 done_f5_17331_17357 (by decide +kernel)
theorem done_p5_17363 : p5_17363.accept 5 ⟨⟨61440000000,66560000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17378 : p5_17378.accept 5 ⟨⟨61440000000,66560000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17363_17389 : f5_17363_17389.accept 5 ⟨⟨61440000000,66560000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17363 done_p5_17378 (by decide +kernel)
theorem done_p5_17394 : p5_17394.accept 5 ⟨⟨66560000000,71680000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17409 : p5_17409.accept 5 ⟨⟨66560000000,71680000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17394_17420 : f5_17394_17420.accept 5 ⟨⟨66560000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17394 done_p5_17409 (by decide +kernel)
theorem done_f5_17363_17420 : f5_17363_17420.accept 5 ⟨⟨61440000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17363_17389 done_f5_17394_17420 (by decide +kernel)
theorem done_f5_17300_17420 : f5_17300_17420.accept 5 ⟨⟨61440000000,71680000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17300_17357 done_f5_17363_17420 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
