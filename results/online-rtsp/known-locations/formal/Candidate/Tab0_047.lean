import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5710 : p0_5710.accept 0 ⟨⟨46080000000,47360000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5733 : p0_5733.accept 0 ⟨⟨47360000000,48640000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5710_5752 : f0_5710_5752.accept 0 ⟨⟨46080000000,48640000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5710 done_p0_5733 (by decide +kernel)
theorem done_p0_5756 : p0_5756.accept 0 ⟨⟨46080000000,47360000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5767 : p0_5767.accept 0 ⟨⟨47360000000,48640000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5756_5787 : f0_5756_5787.accept 0 ⟨⟨46080000000,48640000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5756 done_p0_5767 (by decide +kernel)
theorem done_f0_5710_5787 : f0_5710_5787.accept 0 ⟨⟨46080000000,48640000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5710_5752 done_f0_5756_5787 (by decide +kernel)
theorem done_p0_5794 : p0_5794.accept 0 ⟨⟨48640000000,49920000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5819 : p0_5819.accept 0 ⟨⟨49920000000,51200000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5794_5841 : f0_5794_5841.accept 0 ⟨⟨48640000000,51200000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5794 done_p0_5819 (by decide +kernel)
theorem done_p0_5847 : p0_5847.accept 0 ⟨⟨48640000000,49920000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5867 : p0_5867.accept 0 ⟨⟨49920000000,51200000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5847_5872 : f0_5847_5872.accept 0 ⟨⟨48640000000,51200000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5847 done_p0_5867 (by decide +kernel)
theorem done_f0_5794_5872 : f0_5794_5872.accept 0 ⟨⟨48640000000,51200000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5794_5841 done_f0_5847_5872 (by decide +kernel)
theorem done_f0_5710_5872 : f0_5710_5872.accept 0 ⟨⟨46080000000,51200000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5710_5787 done_f0_5794_5872 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
