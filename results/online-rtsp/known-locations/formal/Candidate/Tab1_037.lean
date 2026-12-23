import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4306 : p1_4306.accept 1 ⟨⟨20480000000,25600000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4321 : p1_4321.accept 1 ⟨⟨20480000000,25600000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4306_4332 : f1_4306_4332.accept 1 ⟨⟨20480000000,25600000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4306 done_p1_4321 (by decide +kernel)
theorem done_p1_4337 : p1_4337.accept 1 ⟨⟨25600000000,30720000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4352 : p1_4352.accept 1 ⟨⟨25600000000,30720000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4337_4363 : f1_4337_4363.accept 1 ⟨⟨25600000000,30720000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4337 done_p1_4352 (by decide +kernel)
theorem done_f1_4306_4363 : f1_4306_4363.accept 1 ⟨⟨20480000000,30720000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4306_4332 done_f1_4337_4363 (by decide +kernel)
theorem done_p1_4369 : p1_4369.accept 1 ⟨⟨20480000000,25600000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4384 : p1_4384.accept 1 ⟨⟨20480000000,25600000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4369_4395 : f1_4369_4395.accept 1 ⟨⟨20480000000,25600000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4369 done_p1_4384 (by decide +kernel)
theorem done_p1_4400 : p1_4400.accept 1 ⟨⟨25600000000,30720000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4415 : p1_4415.accept 1 ⟨⟨25600000000,30720000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4400_4426 : f1_4400_4426.accept 1 ⟨⟨25600000000,30720000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4400 done_p1_4415 (by decide +kernel)
theorem done_f1_4369_4426 : f1_4369_4426.accept 1 ⟨⟨20480000000,30720000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4369_4395 done_f1_4400_4426 (by decide +kernel)
theorem done_f1_4306_4426 : f1_4306_4426.accept 1 ⟨⟨20480000000,30720000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4306_4363 done_f1_4369_4426 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
