import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_23085 : p5_23085.accept 5 ⟨⟨102400000000,107520000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23112 : p5_23112.accept 5 ⟨⟨102400000000,107520000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23085_23135 : f5_23085_23135.accept 5 ⟨⟨102400000000,107520000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23085 done_p5_23112 (by decide +kernel)
theorem done_p5_23141 : p5_23141.accept 5 ⟨⟨107520000000,112640000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23164 : p5_23164.accept 5 ⟨⟨107520000000,112640000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23141_23182 : f5_23141_23182.accept 5 ⟨⟨107520000000,112640000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23141 done_p5_23164 (by decide +kernel)
theorem done_f5_23085_23182 : f5_23085_23182.accept 5 ⟨⟨102400000000,112640000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23085_23135 done_f5_23141_23182 (by decide +kernel)
theorem done_p5_23188 : p5_23188.accept 5 ⟨⟨102400000000,107520000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23209 : p5_23209.accept 5 ⟨⟨102400000000,107520000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23188_23220 : f5_23188_23220.accept 5 ⟨⟨102400000000,107520000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23188 done_p5_23209 (by decide +kernel)
theorem done_p5_23226 : p5_23226.accept 5 ⟨⟨107520000000,112640000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23242 : p5_23242.accept 5 ⟨⟨107520000000,112640000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23226_23253 : f5_23226_23253.accept 5 ⟨⟨107520000000,112640000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23226 done_p5_23242 (by decide +kernel)
theorem done_f5_23188_23253 : f5_23188_23253.accept 5 ⟨⟨102400000000,112640000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23188_23220 done_f5_23226_23253 (by decide +kernel)
theorem done_f5_23085_23253 : f5_23085_23253.accept 5 ⟨⟨102400000000,112640000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_23085_23182 done_f5_23188_23253 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
