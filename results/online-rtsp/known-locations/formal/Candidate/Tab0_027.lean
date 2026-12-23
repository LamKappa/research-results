import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_3424 : p0_3424.accept 0 ⟨⟨20480000000,25600000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3439 : p0_3439.accept 0 ⟨⟨20480000000,25600000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3424_3450 : f0_3424_3450.accept 0 ⟨⟨20480000000,25600000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3424 done_p0_3439 (by decide +kernel)
theorem done_p0_3455 : p0_3455.accept 0 ⟨⟨25600000000,30720000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3470 : p0_3470.accept 0 ⟨⟨25600000000,30720000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3455_3481 : f0_3455_3481.accept 0 ⟨⟨25600000000,30720000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3455 done_p0_3470 (by decide +kernel)
theorem done_f0_3424_3481 : f0_3424_3481.accept 0 ⟨⟨20480000000,30720000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3424_3450 done_f0_3455_3481 (by decide +kernel)
theorem done_p0_3487 : p0_3487.accept 0 ⟨⟨20480000000,25600000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3502 : p0_3502.accept 0 ⟨⟨20480000000,25600000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3487_3513 : f0_3487_3513.accept 0 ⟨⟨20480000000,25600000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3487 done_p0_3502 (by decide +kernel)
theorem done_p0_3518 : p0_3518.accept 0 ⟨⟨25600000000,30720000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3533 : p0_3533.accept 0 ⟨⟨25600000000,30720000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3518_3544 : f0_3518_3544.accept 0 ⟨⟨25600000000,30720000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3518 done_p0_3533 (by decide +kernel)
theorem done_f0_3487_3544 : f0_3487_3544.accept 0 ⟨⟨20480000000,30720000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3487_3513 done_f0_3518_3544 (by decide +kernel)
theorem done_f0_3424_3544 : f0_3424_3544.accept 0 ⟨⟨20480000000,30720000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3424_3481 done_f0_3487_3544 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
