import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_2132 : p4_2132.accept 4 ⟨⟨51200000000,56320000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2156 : p4_2156.accept 4 ⟨⟨56320000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2132_2162 : f4_2132_2162.accept 4 ⟨⟨51200000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2132 done_p4_2156 (by decide +kernel)
theorem done_p4_2166 : p4_2166.accept 4 ⟨⟨51200000000,56320000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2178 : p4_2178.accept 4 ⟨⟨51200000000,56320000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2166_2196 : f4_2166_2196.accept 4 ⟨⟨51200000000,56320000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2166 done_p4_2178 (by decide +kernel)
theorem done_p4_2201 : p4_2201.accept 4 ⟨⟨56320000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2166_2223 : f4_2166_2223.accept 4 ⟨⟨51200000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2166_2196 done_p4_2201 (by decide +kernel)
theorem done_f4_2132_2223 : f4_2132_2223.accept 4 ⟨⟨51200000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2132_2162 done_f4_2166_2223 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
