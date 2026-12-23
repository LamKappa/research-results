import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_562 : p0_562.accept 0 ⟨⟨10240000000,12800000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_579 : p0_579.accept 0 ⟨⟨12800000000,15360000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_562_596 : f0_562_596.accept 0 ⟨⟨10240000000,15360000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_562 done_p0_579 (by decide +kernel)
theorem done_p0_600 : p0_600.accept 0 ⟨⟨10240000000,15360000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_562_623 : f0_562_623.accept 0 ⟨⟨10240000000,15360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_562_596 done_p0_600 (by decide +kernel)
theorem done_p0_629 : p0_629.accept 0 ⟨⟨15360000000,20480000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_657 : p0_657.accept 0 ⟨⟨15360000000,17920000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_672 : p0_672.accept 0 ⟨⟨15360000000,17920000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_657_681 : f0_657_681.accept 0 ⟨⟨15360000000,17920000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_657 done_p0_672 (by decide +kernel)
theorem done_p0_685 : p0_685.accept 0 ⟨⟨17920000000,20480000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_657_704 : f0_657_704.accept 0 ⟨⟨15360000000,20480000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_657_681 done_p0_685 (by decide +kernel)
theorem done_f0_629_704 : f0_629_704.accept 0 ⟨⟨15360000000,20480000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_629 done_f0_657_704 (by decide +kernel)
theorem done_f0_562_704 : f0_562_704.accept 0 ⟨⟨10240000000,20480000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_562_623 done_f0_629_704 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
