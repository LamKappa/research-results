import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5482 : p0_5482.accept 0 ⟨⟨46080000000,47360000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5499 : p0_5499.accept 0 ⟨⟨47360000000,48640000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5482_5510 : f0_5482_5510.accept 0 ⟨⟨46080000000,48640000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5482 done_p0_5499 (by decide +kernel)
theorem done_p0_5516 : p0_5516.accept 0 ⟨⟨46080000000,47360000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5537 : p0_5537.accept 0 ⟨⟨47360000000,48640000000⟩,⟨48640000000,49920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5552 : p0_5552.accept 0 ⟨⟨47360000000,48640000000⟩,⟨49920000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5537_5563 : f0_5537_5563.accept 0 ⟨⟨47360000000,48640000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5537 done_p0_5552 (by decide +kernel)
theorem done_f0_5516_5563 : f0_5516_5563.accept 0 ⟨⟨46080000000,48640000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5516 done_f0_5537_5563 (by decide +kernel)
theorem done_f0_5482_5563 : f0_5482_5563.accept 0 ⟨⟨46080000000,48640000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5482_5510 done_f0_5516_5563 (by decide +kernel)
theorem done_p0_5568 : p0_5568.accept 0 ⟨⟨48640000000,51200000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5586 : p0_5586.accept 0 ⟨⟨48640000000,49920000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5611 : p0_5611.accept 0 ⟨⟨49920000000,51200000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5586_5622 : f0_5586_5622.accept 0 ⟨⟨48640000000,51200000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5586 done_p0_5611 (by decide +kernel)
theorem done_f0_5568_5622 : f0_5568_5622.accept 0 ⟨⟨48640000000,51200000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5568 done_f0_5586_5622 (by decide +kernel)
theorem done_f0_5482_5622 : f0_5482_5622.accept 0 ⟨⟨46080000000,51200000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5482_5563 done_f0_5568_5622 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
