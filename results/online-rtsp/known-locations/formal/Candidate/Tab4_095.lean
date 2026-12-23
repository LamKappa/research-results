import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12282 : p4_12282.accept 4 ⟨⟨122880000000,133120000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12306 : p4_12306.accept 4 ⟨⟨133120000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12282_12327 : f4_12282_12327.accept 4 ⟨⟨122880000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12282 done_p4_12306 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
