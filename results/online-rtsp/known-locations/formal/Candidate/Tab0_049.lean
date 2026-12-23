import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5930 : p0_5930.accept 0 ⟨⟨51200000000,53760000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5952 : p0_5952.accept 0 ⟨⟨53760000000,56320000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5930_5965 : f0_5930_5965.accept 0 ⟨⟨51200000000,56320000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5930 done_p0_5952 (by decide +kernel)
theorem done_p0_5970 : p0_5970.accept 0 ⟨⟨51200000000,53760000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5997 : p0_5997.accept 0 ⟨⟨53760000000,56320000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5970_6006 : f0_5970_6006.accept 0 ⟨⟨51200000000,56320000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5970 done_p0_5997 (by decide +kernel)
theorem done_f0_5930_6006 : f0_5930_6006.accept 0 ⟨⟨51200000000,56320000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5930_5965 done_f0_5970_6006 (by decide +kernel)
theorem done_p0_6011 : p0_6011.accept 0 ⟨⟨56320000000,61440000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6033 : p0_6033.accept 0 ⟨⟨56320000000,61440000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6011_6047 : f0_6011_6047.accept 0 ⟨⟨56320000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6011 done_p0_6033 (by decide +kernel)
theorem done_f0_5930_6047 : f0_5930_6047.accept 0 ⟨⟨51200000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5930_6006 done_f0_6011_6047 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
