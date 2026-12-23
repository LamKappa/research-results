import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24156 : p5_24156.accept 5 ⟨⟨102400000000,107520000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24171 : p5_24171.accept 5 ⟨⟨102400000000,107520000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24156_24182 : f5_24156_24182.accept 5 ⟨⟨102400000000,107520000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24156 done_p5_24171 (by decide +kernel)
theorem done_p5_24187 : p5_24187.accept 5 ⟨⟨107520000000,112640000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24202 : p5_24202.accept 5 ⟨⟨107520000000,112640000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24187_24213 : f5_24187_24213.accept 5 ⟨⟨107520000000,112640000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24187 done_p5_24202 (by decide +kernel)
theorem done_f5_24156_24213 : f5_24156_24213.accept 5 ⟨⟨102400000000,112640000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24156_24182 done_f5_24187_24213 (by decide +kernel)
theorem done_p5_24219 : p5_24219.accept 5 ⟨⟨102400000000,107520000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24234 : p5_24234.accept 5 ⟨⟨102400000000,107520000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24219_24245 : f5_24219_24245.accept 5 ⟨⟨102400000000,107520000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24219 done_p5_24234 (by decide +kernel)
theorem done_p5_24250 : p5_24250.accept 5 ⟨⟨107520000000,112640000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24265 : p5_24265.accept 5 ⟨⟨107520000000,112640000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24250_24276 : f5_24250_24276.accept 5 ⟨⟨107520000000,112640000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24250 done_p5_24265 (by decide +kernel)
theorem done_f5_24219_24276 : f5_24219_24276.accept 5 ⟨⟨102400000000,112640000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24219_24245 done_f5_24250_24276 (by decide +kernel)
theorem done_f5_24156_24276 : f5_24156_24276.accept 5 ⟨⟨102400000000,112640000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_24156_24213 done_f5_24219_24276 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
