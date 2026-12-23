import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_3055 : p4_3055.accept 4 ⟨⟨51200000000,53760000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3080 : p4_3080.accept 4 ⟨⟨53760000000,55040000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3089 : p4_3089.accept 4 ⟨⟨55040000000,56320000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3080_3105 : f4_3080_3105.accept 4 ⟨⟨53760000000,56320000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3080 done_p4_3089 (by decide +kernel)
theorem done_p4_3110 : p4_3110.accept 4 ⟨⟨53760000000,56320000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3080_3122 : f4_3080_3122.accept 4 ⟨⟨53760000000,56320000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_3080_3105 done_p4_3110 (by decide +kernel)
theorem done_f4_3055_3122 : f4_3055_3122.accept 4 ⟨⟨51200000000,56320000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3055 done_f4_3080_3122 (by decide +kernel)
theorem done_p4_3126 : p4_3126.accept 4 ⟨⟨51200000000,53760000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3137 : p4_3137.accept 4 ⟨⟨53760000000,56320000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3126_3153 : f4_3126_3153.accept 4 ⟨⟨51200000000,56320000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3126 done_p4_3137 (by decide +kernel)
theorem done_f4_3055_3153 : f4_3055_3153.accept 4 ⟨⟨51200000000,56320000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_3055_3122 done_f4_3126_3153 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
