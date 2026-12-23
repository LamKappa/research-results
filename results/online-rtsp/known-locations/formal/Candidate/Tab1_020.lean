import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_2453 : p1_2453.accept 1 ⟨⟨20480000000,30720000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2468 : p1_2468.accept 1 ⟨⟨20480000000,30720000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2453_2479 : f1_2453_2479.accept 1 ⟨⟨20480000000,30720000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2453 done_p1_2468 (by decide +kernel)
theorem done_p1_2484 : p1_2484.accept 1 ⟨⟨30720000000,40960000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2499 : p1_2499.accept 1 ⟨⟨30720000000,40960000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2484_2510 : f1_2484_2510.accept 1 ⟨⟨30720000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2484 done_p1_2499 (by decide +kernel)
theorem done_f1_2453_2510 : f1_2453_2510.accept 1 ⟨⟨20480000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2453_2479 done_f1_2484_2510 (by decide +kernel)
theorem done_p1_2517 : p1_2517.accept 1 ⟨⟨20480000000,25600000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2532 : p1_2532.accept 1 ⟨⟨20480000000,25600000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2517_2549 : f1_2517_2549.accept 1 ⟨⟨20480000000,25600000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2517 done_p1_2532 (by decide +kernel)
theorem done_p1_2553 : p1_2553.accept 1 ⟨⟨25600000000,30720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2517_2574 : f1_2517_2574.accept 1 ⟨⟨20480000000,30720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2517_2549 done_p1_2553 (by decide +kernel)
theorem done_p1_2579 : p1_2579.accept 1 ⟨⟨30720000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2517_2601 : f1_2517_2601.accept 1 ⟨⟨20480000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2517_2574 done_p1_2579 (by decide +kernel)
theorem done_f1_2453_2601 : f1_2453_2601.accept 1 ⟨⟨20480000000,40960000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2453_2510 done_f1_2517_2601 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
