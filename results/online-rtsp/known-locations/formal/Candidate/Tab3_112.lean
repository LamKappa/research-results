import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_14350 : p3_14350.accept 3 ⟨⟨40960000000,51200000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14365 : p3_14365.accept 3 ⟨⟨40960000000,51200000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14350_14376 : f3_14350_14376.accept 3 ⟨⟨40960000000,51200000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14350 done_p3_14365 (by decide +kernel)
theorem done_p3_14381 : p3_14381.accept 3 ⟨⟨51200000000,61440000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14396 : p3_14396.accept 3 ⟨⟨51200000000,61440000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14381_14407 : f3_14381_14407.accept 3 ⟨⟨51200000000,61440000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14381 done_p3_14396 (by decide +kernel)
theorem done_f3_14350_14407 : f3_14350_14407.accept 3 ⟨⟨40960000000,61440000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14350_14376 done_f3_14381_14407 (by decide +kernel)
theorem done_p3_14413 : p3_14413.accept 3 ⟨⟨40960000000,51200000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14428 : p3_14428.accept 3 ⟨⟨40960000000,51200000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14413_14439 : f3_14413_14439.accept 3 ⟨⟨40960000000,51200000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14413 done_p3_14428 (by decide +kernel)
theorem done_p3_14444 : p3_14444.accept 3 ⟨⟨51200000000,61440000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14459 : p3_14459.accept 3 ⟨⟨51200000000,61440000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14444_14470 : f3_14444_14470.accept 3 ⟨⟨51200000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14444 done_p3_14459 (by decide +kernel)
theorem done_f3_14413_14470 : f3_14413_14470.accept 3 ⟨⟨40960000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14413_14439 done_f3_14444_14470 (by decide +kernel)
theorem done_f3_14350_14470 : f3_14350_14470.accept 3 ⟨⟨40960000000,61440000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14350_14407 done_f3_14413_14470 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
