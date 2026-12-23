import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_2269 : p0_2269.accept 0 ⟨⟨20480000000,23040000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2291 : p0_2291.accept 0 ⟨⟨23040000000,25600000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2309 : p0_2309.accept 0 ⟨⟨23040000000,25600000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2291_2320 : f0_2291_2320.accept 0 ⟨⟨23040000000,25600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2291 done_p0_2309 (by decide +kernel)
theorem done_f0_2269_2320 : f0_2269_2320.accept 0 ⟨⟨20480000000,25600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_2269 done_f0_2291_2320 (by decide +kernel)
theorem done_p0_2325 : p0_2325.accept 0 ⟨⟨20480000000,23040000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2336 : p0_2336.accept 0 ⟨⟨23040000000,25600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2325_2349 : f0_2325_2349.accept 0 ⟨⟨20480000000,25600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_2325 done_p0_2336 (by decide +kernel)
theorem done_f0_2269_2349 : f0_2269_2349.accept 0 ⟨⟨20480000000,25600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_2269_2320 done_f0_2325_2349 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
