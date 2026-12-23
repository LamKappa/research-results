import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_439 : p3_439.accept 3 ⟨⟨10240000000,15360000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_454 : p3_454.accept 3 ⟨⟨10240000000,15360000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_439_465 : f3_439_465.accept 3 ⟨⟨10240000000,15360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_439 done_p3_454 (by decide +kernel)
theorem done_p3_470 : p3_470.accept 3 ⟨⟨15360000000,20480000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_485 : p3_485.accept 3 ⟨⟨15360000000,20480000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_470_498 : f3_470_498.accept 3 ⟨⟨15360000000,20480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_470 done_p3_485 (by decide +kernel)
theorem done_f3_439_498 : f3_439_498.accept 3 ⟨⟨10240000000,20480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_439_465 done_f3_470_498 (by decide +kernel)
theorem done_p3_504 : p3_504.accept 3 ⟨⟨10240000000,15360000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_519 : p3_519.accept 3 ⟨⟨10240000000,15360000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_504_530 : f3_504_530.accept 3 ⟨⟨10240000000,15360000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_504 done_p3_519 (by decide +kernel)
theorem done_p3_535 : p3_535.accept 3 ⟨⟨15360000000,20480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_550 : p3_550.accept 3 ⟨⟨15360000000,20480000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_535_563 : f3_535_563.accept 3 ⟨⟨15360000000,20480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_535 done_p3_550 (by decide +kernel)
theorem done_f3_504_563 : f3_504_563.accept 3 ⟨⟨10240000000,20480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_504_530 done_f3_535_563 (by decide +kernel)
theorem done_f3_439_563 : f3_439_563.accept 3 ⟨⟨10240000000,20480000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_439_498 done_f3_504_563 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
