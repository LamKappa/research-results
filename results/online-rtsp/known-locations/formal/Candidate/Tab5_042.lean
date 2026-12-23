import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_5219 : p5_5219.accept 5 ⟨⟨25600000000,28160000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5234 : p5_5234.accept 5 ⟨⟨25600000000,28160000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5219_5245 : f5_5219_5245.accept 5 ⟨⟨25600000000,28160000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5219 done_p5_5234 (by decide +kernel)
theorem done_p5_5250 : p5_5250.accept 5 ⟨⟨28160000000,30720000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5265 : p5_5265.accept 5 ⟨⟨28160000000,30720000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5250_5276 : f5_5250_5276.accept 5 ⟨⟨28160000000,30720000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5250 done_p5_5265 (by decide +kernel)
theorem done_f5_5219_5276 : f5_5219_5276.accept 5 ⟨⟨25600000000,30720000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5219_5245 done_f5_5250_5276 (by decide +kernel)
theorem done_p5_5282 : p5_5282.accept 5 ⟨⟨25600000000,28160000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5297 : p5_5297.accept 5 ⟨⟨25600000000,28160000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5282_5308 : f5_5282_5308.accept 5 ⟨⟨25600000000,28160000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5282 done_p5_5297 (by decide +kernel)
theorem done_p5_5313 : p5_5313.accept 5 ⟨⟨28160000000,30720000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5328 : p5_5328.accept 5 ⟨⟨28160000000,30720000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5313_5339 : f5_5313_5339.accept 5 ⟨⟨28160000000,30720000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5313 done_p5_5328 (by decide +kernel)
theorem done_f5_5282_5339 : f5_5282_5339.accept 5 ⟨⟨25600000000,30720000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5282_5308 done_f5_5313_5339 (by decide +kernel)
theorem done_f5_5219_5339 : f5_5219_5339.accept 5 ⟨⟨25600000000,30720000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_5219_5276 done_f5_5282_5339 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
