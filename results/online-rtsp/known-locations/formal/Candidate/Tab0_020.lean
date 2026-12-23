import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_2484 : p0_2484.accept 0 ⟨⟨20480000000,25600000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2501 : p0_2501.accept 0 ⟨⟨20480000000,25600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2484_2514 : f0_2484_2514.accept 0 ⟨⟨20480000000,25600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2484 done_p0_2501 (by decide +kernel)
theorem done_p0_2521 : p0_2521.accept 0 ⟨⟨25600000000,28160000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2540 : p0_2540.accept 0 ⟨⟨28160000000,30720000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2521_2560 : f0_2521_2560.accept 0 ⟨⟨25600000000,30720000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_2521 done_p0_2540 (by decide +kernel)
theorem done_p0_2564 : p0_2564.accept 0 ⟨⟨25600000000,30720000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2521_2587 : f0_2521_2587.accept 0 ⟨⟨25600000000,30720000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_2521_2560 done_p0_2564 (by decide +kernel)
theorem done_f0_2484_2587 : f0_2484_2587.accept 0 ⟨⟨20480000000,30720000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2484_2514 done_f0_2521_2587 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
