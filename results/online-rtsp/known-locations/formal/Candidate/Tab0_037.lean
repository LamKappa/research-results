import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4634 : p0_4634.accept 0 ⟨⟨40960000000,46080000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4652 : p0_4652.accept 0 ⟨⟨46080000000,51200000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4669 : p0_4669.accept 0 ⟨⟨46080000000,51200000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4652_4680 : f0_4652_4680.accept 0 ⟨⟨46080000000,51200000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4652 done_p0_4669 (by decide +kernel)
theorem done_f0_4634_4680 : f0_4634_4680.accept 0 ⟨⟨40960000000,51200000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4634 done_f0_4652_4680 (by decide +kernel)
theorem done_p0_4686 : p0_4686.accept 0 ⟨⟨51200000000,56320000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4706 : p0_4706.accept 0 ⟨⟨51200000000,56320000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4686_4714 : f0_4686_4714.accept 0 ⟨⟨51200000000,56320000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4686 done_p0_4706 (by decide +kernel)
theorem done_p0_4720 : p0_4720.accept 0 ⟨⟨56320000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4686_4739 : f0_4686_4739.accept 0 ⟨⟨51200000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4686_4714 done_p0_4720 (by decide +kernel)
theorem done_f0_4634_4739 : f0_4634_4739.accept 0 ⟨⟨40960000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4634_4680 done_f0_4686_4739 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
