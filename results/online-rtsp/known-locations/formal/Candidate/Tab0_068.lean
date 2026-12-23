import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8268 : p0_8268.accept 0 ⟨⟨102400000000,112640000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8291 : p0_8291.accept 0 ⟨⟨102400000000,104960000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8306 : p0_8306.accept 0 ⟨⟨104960000000,107520000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8291_8320 : f0_8291_8320.accept 0 ⟨⟨102400000000,107520000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8291 done_p0_8306 (by decide +kernel)
theorem done_p0_8324 : p0_8324.accept 0 ⟨⟨102400000000,107520000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8291_8331 : f0_8291_8331.accept 0 ⟨⟨102400000000,107520000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8291_8320 done_p0_8324 (by decide +kernel)
theorem done_p0_8337 : p0_8337.accept 0 ⟨⟨107520000000,110080000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8348 : p0_8348.accept 0 ⟨⟨107520000000,110080000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8337_8362 : f0_8337_8362.accept 0 ⟨⟨107520000000,110080000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8337 done_p0_8348 (by decide +kernel)
theorem done_p0_8366 : p0_8366.accept 0 ⟨⟨110080000000,112640000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8337_8389 : f0_8337_8389.accept 0 ⟨⟨107520000000,112640000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8337_8362 done_p0_8366 (by decide +kernel)
theorem done_p0_8393 : p0_8393.accept 0 ⟨⟨107520000000,112640000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8337_8402 : f0_8337_8402.accept 0 ⟨⟨107520000000,112640000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8337_8389 done_p0_8393 (by decide +kernel)
theorem done_f0_8291_8402 : f0_8291_8402.accept 0 ⟨⟨102400000000,112640000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8291_8331 done_f0_8337_8402 (by decide +kernel)
theorem done_f0_8268_8402 : f0_8268_8402.accept 0 ⟨⟨102400000000,112640000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8268 done_f0_8291_8402 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
