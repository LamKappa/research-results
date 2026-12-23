import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_187 : p0_187.accept 0 ⟨⟨5120000000,10240000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_206 : p0_206.accept 0 ⟨⟨5120000000,10240000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_187_222 : f0_187_222.accept 0 ⟨⟨5120000000,10240000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_187 done_p0_206 (by decide +kernel)
theorem done_p0_226 : p0_226.accept 0 ⟨⟨5120000000,10240000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_245 : p0_245.accept 0 ⟨⟨5120000000,10240000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_226_261 : f0_226_261.accept 0 ⟨⟨5120000000,10240000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_226 done_p0_245 (by decide +kernel)
theorem done_f0_187_261 : f0_187_261.accept 0 ⟨⟨5120000000,10240000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_187_222 done_f0_226_261 (by decide +kernel)
theorem done_p0_266 : p0_266.accept 0 ⟨⟨5120000000,10240000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_285 : p0_285.accept 0 ⟨⟨5120000000,10240000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_266_301 : f0_266_301.accept 0 ⟨⟨5120000000,10240000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_266 done_p0_285 (by decide +kernel)
theorem done_p0_305 : p0_305.accept 0 ⟨⟨5120000000,10240000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_324 : p0_324.accept 0 ⟨⟨5120000000,10240000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_305_340 : f0_305_340.accept 0 ⟨⟨5120000000,10240000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_305 done_p0_324 (by decide +kernel)
theorem done_f0_266_340 : f0_266_340.accept 0 ⟨⟨5120000000,10240000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_266_301 done_f0_305_340 (by decide +kernel)
theorem done_f0_187_340 : f0_187_340.accept 0 ⟨⟨5120000000,10240000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_187_261 done_f0_266_340 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
