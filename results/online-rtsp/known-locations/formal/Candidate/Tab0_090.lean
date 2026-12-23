import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9450 : p0_9450.accept 0 ⟨⟨161280000000,161920000000⟩,⟨3840000000,4160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9463 : p0_9463.accept 0 ⟨⟨161280000000,161920000000⟩,⟨4160000000,4480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9450_9482 : f0_9450_9482.accept 0 ⟨⟨161280000000,161920000000⟩,⟨3840000000,4480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9450 done_p0_9463 (by decide +kernel)
theorem done_p0_9483 : p0_9483.accept 0 ⟨⟨161920000000,162560000000⟩,⟨3840000000,4480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9450_9483 : f0_9450_9483.accept 0 ⟨⟨161280000000,162560000000⟩,⟨3840000000,4480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9450_9482 done_p0_9483 (by decide +kernel)
theorem done_p0_9489 : p0_9489.accept 0 ⟨⟨161280000000,161920000000⟩,⟨4480000000,4800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9516 : p0_9516.accept 0 ⟨⟨161280000000,161920000000⟩,⟨4800000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9489_9523 : f0_9489_9523.accept 0 ⟨⟨161280000000,161920000000⟩,⟨4480000000,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9489 done_p0_9516 (by decide +kernel)
theorem done_p0_9524 : p0_9524.accept 0 ⟨⟨161920000000,162560000000⟩,⟨4480000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9489_9524 : f0_9489_9524.accept 0 ⟨⟨161280000000,162560000000⟩,⟨4480000000,5120000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9489_9523 done_p0_9524 (by decide +kernel)
theorem done_f0_9450_9524 : f0_9450_9524.accept 0 ⟨⟨161280000000,162560000000⟩,⟨3840000000,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9450_9483 done_f0_9489_9524 (by decide +kernel)
theorem done_p0_9525 : p0_9525.accept 0 ⟨⟨162560000000,163840000000⟩,⟨3840000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9450_9525 : f0_9450_9525.accept 0 ⟨⟨161280000000,163840000000⟩,⟨3840000000,5120000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9450_9524 done_p0_9525 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
