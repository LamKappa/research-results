import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_2517 : p3_2517.accept 3 ⟨⟨30720000000,40960000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2543 : p3_2543.accept 3 ⟨⟨30720000000,35840000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2556 : p3_2556.accept 3 ⟨⟨30720000000,35840000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2543_2571 : f3_2543_2571.accept 3 ⟨⟨30720000000,35840000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2543 done_p3_2556 (by decide +kernel)
theorem done_p3_2575 : p3_2575.accept 3 ⟨⟨35840000000,40960000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2543_2592 : f3_2543_2592.accept 3 ⟨⟨30720000000,40960000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2543_2571 done_p3_2575 (by decide +kernel)
theorem done_f3_2517_2592 : f3_2517_2592.accept 3 ⟨⟨30720000000,40960000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2517 done_f3_2543_2592 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
