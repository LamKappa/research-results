import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_3673 : p5_3673.accept 5 ⟨⟨10240000000,15360000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3688 : p5_3688.accept 5 ⟨⟨10240000000,15360000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3673_3699 : f5_3673_3699.accept 5 ⟨⟨10240000000,15360000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3673 done_p5_3688 (by decide +kernel)
theorem done_p5_3704 : p5_3704.accept 5 ⟨⟨15360000000,20480000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3719 : p5_3719.accept 5 ⟨⟨15360000000,20480000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3704_3730 : f5_3704_3730.accept 5 ⟨⟨15360000000,20480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3704 done_p5_3719 (by decide +kernel)
theorem done_f5_3673_3730 : f5_3673_3730.accept 5 ⟨⟨10240000000,20480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3673_3699 done_f5_3704_3730 (by decide +kernel)
theorem done_p5_3736 : p5_3736.accept 5 ⟨⟨10240000000,15360000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3751 : p5_3751.accept 5 ⟨⟨10240000000,15360000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3736_3762 : f5_3736_3762.accept 5 ⟨⟨10240000000,15360000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3736 done_p5_3751 (by decide +kernel)
theorem done_p5_3767 : p5_3767.accept 5 ⟨⟨15360000000,20480000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3782 : p5_3782.accept 5 ⟨⟨15360000000,20480000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3767_3793 : f5_3767_3793.accept 5 ⟨⟨15360000000,20480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3767 done_p5_3782 (by decide +kernel)
theorem done_f5_3736_3793 : f5_3736_3793.accept 5 ⟨⟨10240000000,20480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3736_3762 done_f5_3767_3793 (by decide +kernel)
theorem done_f5_3673_3793 : f5_3673_3793.accept 5 ⟨⟨10240000000,20480000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_3673_3730 done_f5_3736_3793 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
