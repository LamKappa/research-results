import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_195 : p1_195.accept 1 ⟨⟨5120000000,10240000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_214 : p1_214.accept 1 ⟨⟨5120000000,10240000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_195_230 : f1_195_230.accept 1 ⟨⟨5120000000,10240000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_195 done_p1_214 (by decide +kernel)
theorem done_p1_234 : p1_234.accept 1 ⟨⟨5120000000,10240000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_253 : p1_253.accept 1 ⟨⟨5120000000,10240000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_234_269 : f1_234_269.accept 1 ⟨⟨5120000000,10240000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_234 done_p1_253 (by decide +kernel)
theorem done_f1_195_269 : f1_195_269.accept 1 ⟨⟨5120000000,10240000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_195_230 done_f1_234_269 (by decide +kernel)
theorem done_p1_274 : p1_274.accept 1 ⟨⟨5120000000,10240000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_293 : p1_293.accept 1 ⟨⟨5120000000,10240000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_274_309 : f1_274_309.accept 1 ⟨⟨5120000000,10240000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_274 done_p1_293 (by decide +kernel)
theorem done_p1_313 : p1_313.accept 1 ⟨⟨5120000000,10240000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_332 : p1_332.accept 1 ⟨⟨5120000000,10240000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_313_348 : f1_313_348.accept 1 ⟨⟨5120000000,10240000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_313 done_p1_332 (by decide +kernel)
theorem done_f1_274_348 : f1_274_348.accept 1 ⟨⟨5120000000,10240000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_274_309 done_f1_313_348 (by decide +kernel)
theorem done_f1_195_348 : f1_195_348.accept 1 ⟨⟨5120000000,10240000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_195_269 done_f1_274_348 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
