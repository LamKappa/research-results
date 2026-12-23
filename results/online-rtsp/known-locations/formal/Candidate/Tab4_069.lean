import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8978 : p4_8978.accept 4 ⟨⟨71680000000,74240000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9003 : p4_9003.accept 4 ⟨⟨74240000000,76800000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8978_9023 : f4_8978_9023.accept 4 ⟨⟨71680000000,76800000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8978 done_p4_9003 (by decide +kernel)
theorem done_p4_9027 : p4_9027.accept 4 ⟨⟨71680000000,74240000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9048 : p4_9048.accept 4 ⟨⟨74240000000,76800000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9027_9052 : f4_9027_9052.accept 4 ⟨⟨71680000000,76800000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_9027 done_p4_9048 (by decide +kernel)
theorem done_f4_8978_9052 : f4_8978_9052.accept 4 ⟨⟨71680000000,76800000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8978_9023 done_f4_9027_9052 (by decide +kernel)
theorem done_p4_9057 : p4_9057.accept 4 ⟨⟨76800000000,81920000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9072 : p4_9072.accept 4 ⟨⟨76800000000,81920000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9057_9083 : f4_9057_9083.accept 4 ⟨⟨76800000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9057 done_p4_9072 (by decide +kernel)
theorem done_f4_8978_9083 : f4_8978_9083.accept 4 ⟨⟨71680000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8978_9052 done_f4_9057_9083 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
