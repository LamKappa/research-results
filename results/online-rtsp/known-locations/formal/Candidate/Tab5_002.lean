import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_195 : p5_195.accept 5 ⟨⟨5120000000,10240000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_214 : p5_214.accept 5 ⟨⟨5120000000,10240000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_195_230 : f5_195_230.accept 5 ⟨⟨5120000000,10240000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_195 done_p5_214 (by decide +kernel)
theorem done_p5_234 : p5_234.accept 5 ⟨⟨5120000000,10240000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_253 : p5_253.accept 5 ⟨⟨5120000000,10240000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_234_269 : f5_234_269.accept 5 ⟨⟨5120000000,10240000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_234 done_p5_253 (by decide +kernel)
theorem done_f5_195_269 : f5_195_269.accept 5 ⟨⟨5120000000,10240000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_195_230 done_f5_234_269 (by decide +kernel)
theorem done_p5_274 : p5_274.accept 5 ⟨⟨5120000000,10240000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_293 : p5_293.accept 5 ⟨⟨5120000000,10240000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_274_315 : f5_274_315.accept 5 ⟨⟨5120000000,10240000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_274 done_p5_293 (by decide +kernel)
theorem done_p5_321 : p5_321.accept 5 ⟨⟨5120000000,10240000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_336 : p5_336.accept 5 ⟨⟨5120000000,10240000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_321_347 : f5_321_347.accept 5 ⟨⟨5120000000,10240000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_321 done_p5_336 (by decide +kernel)
theorem done_p5_352 : p5_352.accept 5 ⟨⟨5120000000,10240000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_367 : p5_367.accept 5 ⟨⟨5120000000,10240000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_352_378 : f5_352_378.accept 5 ⟨⟨5120000000,10240000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_352 done_p5_367 (by decide +kernel)
theorem done_f5_321_378 : f5_321_378.accept 5 ⟨⟨5120000000,10240000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_321_347 done_f5_352_378 (by decide +kernel)
theorem done_f5_274_378 : f5_274_378.accept 5 ⟨⟨5120000000,10240000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_274_315 done_f5_321_378 (by decide +kernel)
theorem done_f5_195_378 : f5_195_378.accept 5 ⟨⟨5120000000,10240000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_195_269 done_f5_274_378 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
