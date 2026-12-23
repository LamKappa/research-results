import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_25307 : p5_25307.accept 5 ⟨⟨102400000000,112640000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25331 : p5_25331.accept 5 ⟨⟨102400000000,112640000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25307_25342 : f5_25307_25342.accept 5 ⟨⟨102400000000,112640000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25307 done_p5_25331 (by decide +kernel)
theorem done_p5_25348 : p5_25348.accept 5 ⟨⟨112640000000,122880000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25374 : p5_25374.accept 5 ⟨⟨112640000000,122880000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25348_25385 : f5_25348_25385.accept 5 ⟨⟨112640000000,122880000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25348 done_p5_25374 (by decide +kernel)
theorem done_f5_25307_25385 : f5_25307_25385.accept 5 ⟨⟨102400000000,122880000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25307_25342 done_f5_25348_25385 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
