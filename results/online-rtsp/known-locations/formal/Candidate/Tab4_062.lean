import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8112 : p4_8112.accept 4 ⟨⟨51200000000,53760000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8129 : p4_8129.accept 4 ⟨⟨53760000000,56320000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8112_8140 : f4_8112_8140.accept 4 ⟨⟨51200000000,56320000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8112 done_p4_8129 (by decide +kernel)
theorem done_p4_8145 : p4_8145.accept 4 ⟨⟨51200000000,53760000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8160 : p4_8160.accept 4 ⟨⟨53760000000,56320000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8145_8171 : f4_8145_8171.accept 4 ⟨⟨51200000000,56320000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8145 done_p4_8160 (by decide +kernel)
theorem done_f4_8112_8171 : f4_8112_8171.accept 4 ⟨⟨51200000000,56320000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8112_8140 done_f4_8145_8171 (by decide +kernel)
theorem done_p4_8177 : p4_8177.accept 4 ⟨⟨56320000000,61440000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8204 : p4_8204.accept 4 ⟨⟨56320000000,61440000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8177_8224 : f4_8177_8224.accept 4 ⟨⟨56320000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8177 done_p4_8204 (by decide +kernel)
theorem done_f4_8112_8224 : f4_8112_8224.accept 4 ⟨⟨51200000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8112_8171 done_f4_8177_8224 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
