import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5878 : p0_5878.accept 0 ⟨⟨46080000000,48640000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5901 : p0_5901.accept 0 ⟨⟨48640000000,51200000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5878_5921 : f0_5878_5921.accept 0 ⟨⟨46080000000,51200000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5878 done_p0_5901 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
