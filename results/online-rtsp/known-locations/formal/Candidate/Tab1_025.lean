import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_3130 : p1_3130.accept 1 ⟨⟨30720000000,35840000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3143 : p1_3143.accept 1 ⟨⟨30720000000,35840000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3130_3156 : f1_3130_3156.accept 1 ⟨⟨30720000000,35840000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3130 done_p1_3143 (by decide +kernel)
theorem done_p1_3161 : p1_3161.accept 1 ⟨⟨35840000000,40960000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3130_3179 : f1_3130_3179.accept 1 ⟨⟨30720000000,40960000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3130_3156 done_p1_3161 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
