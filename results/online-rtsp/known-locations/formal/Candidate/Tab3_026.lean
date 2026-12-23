import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_3271 : p3_3271.accept 3 ⟨⟨20480000000,25600000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3294 : p3_3294.accept 3 ⟨⟨20480000000,25600000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3271_3310 : f3_3271_3310.accept 3 ⟨⟨20480000000,25600000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3271 done_p3_3294 (by decide +kernel)
theorem done_p3_3315 : p3_3315.accept 3 ⟨⟨25600000000,30720000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3336 : p3_3336.accept 3 ⟨⟨25600000000,30720000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3315_3351 : f3_3315_3351.accept 3 ⟨⟨25600000000,30720000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3315 done_p3_3336 (by decide +kernel)
theorem done_f3_3271_3351 : f3_3271_3351.accept 3 ⟨⟨20480000000,30720000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3271_3310 done_f3_3315_3351 (by decide +kernel)
theorem done_p3_3357 : p3_3357.accept 3 ⟨⟨20480000000,23040000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3369 : p3_3369.accept 3 ⟨⟨23040000000,25600000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3357_3386 : f3_3357_3386.accept 3 ⟨⟨20480000000,25600000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3357 done_p3_3369 (by decide +kernel)
theorem done_p3_3390 : p3_3390.accept 3 ⟨⟨20480000000,23040000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3398 : p3_3398.accept 3 ⟨⟨23040000000,25600000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3390_3415 : f3_3390_3415.accept 3 ⟨⟨20480000000,25600000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3390 done_p3_3398 (by decide +kernel)
theorem done_f3_3357_3415 : f3_3357_3415.accept 3 ⟨⟨20480000000,25600000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3357_3386 done_f3_3390_3415 (by decide +kernel)
theorem done_p3_3420 : p3_3420.accept 3 ⟨⟨25600000000,30720000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3435 : p3_3435.accept 3 ⟨⟨25600000000,30720000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3420_3446 : f3_3420_3446.accept 3 ⟨⟨25600000000,30720000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3420 done_p3_3435 (by decide +kernel)
theorem done_f3_3357_3446 : f3_3357_3446.accept 3 ⟨⟨20480000000,30720000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3357_3415 done_f3_3420_3446 (by decide +kernel)
theorem done_f3_3271_3446 : f3_3271_3446.accept 3 ⟨⟨20480000000,30720000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3271_3351 done_f3_3357_3446 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
