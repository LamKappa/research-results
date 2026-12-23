import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_3282 : p1_3282.accept 1 ⟨⟨30720000000,32000000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3292 : p1_3292.accept 1 ⟨⟨32000000000,33280000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3282_3313 : f1_3282_3313.accept 1 ⟨⟨30720000000,33280000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3282 done_p1_3292 (by decide +kernel)
theorem done_p1_3317 : p1_3317.accept 1 ⟨⟨30720000000,33280000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3282_3328 : f1_3282_3328.accept 1 ⟨⟨30720000000,33280000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3282_3313 done_p1_3317 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
