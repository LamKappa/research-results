import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_13809 : p5_13809.accept 5 ⟨⟨51200000000,53760000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13824 : p5_13824.accept 5 ⟨⟨53760000000,56320000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13809_13835 : f5_13809_13835.accept 5 ⟨⟨51200000000,56320000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_13809 done_p5_13824 (by decide +kernel)
theorem done_p5_13840 : p5_13840.accept 5 ⟨⟨51200000000,53760000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13855 : p5_13855.accept 5 ⟨⟨53760000000,56320000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13840_13870 : f5_13840_13870.accept 5 ⟨⟨51200000000,56320000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_13840 done_p5_13855 (by decide +kernel)
theorem done_f5_13809_13870 : f5_13809_13870.accept 5 ⟨⟨51200000000,56320000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_13809_13835 done_f5_13840_13870 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
