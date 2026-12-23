import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_8170 : p5_8170.accept 5 ⟨⟨20480000000,25600000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8185 : p5_8185.accept 5 ⟨⟨20480000000,25600000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8170_8198 : f5_8170_8198.accept 5 ⟨⟨20480000000,25600000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8170 done_p5_8185 (by decide +kernel)
theorem done_p5_8203 : p5_8203.accept 5 ⟨⟨25600000000,30720000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8218 : p5_8218.accept 5 ⟨⟨25600000000,30720000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8203_8229 : f5_8203_8229.accept 5 ⟨⟨25600000000,30720000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8203 done_p5_8218 (by decide +kernel)
theorem done_f5_8170_8229 : f5_8170_8229.accept 5 ⟨⟨20480000000,30720000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8170_8198 done_f5_8203_8229 (by decide +kernel)
theorem done_p5_8236 : p5_8236.accept 5 ⟨⟨20480000000,25600000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8252 : p5_8252.accept 5 ⟨⟨20480000000,25600000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8236_8263 : f5_8236_8263.accept 5 ⟨⟨20480000000,25600000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8236 done_p5_8252 (by decide +kernel)
theorem done_p5_8268 : p5_8268.accept 5 ⟨⟨25600000000,30720000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8283 : p5_8283.accept 5 ⟨⟨25600000000,30720000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8268_8294 : f5_8268_8294.accept 5 ⟨⟨25600000000,30720000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8268 done_p5_8283 (by decide +kernel)
theorem done_f5_8236_8294 : f5_8236_8294.accept 5 ⟨⟨20480000000,30720000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8236_8263 done_f5_8268_8294 (by decide +kernel)
theorem done_f5_8170_8294 : f5_8170_8294.accept 5 ⟨⟨20480000000,30720000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_8170_8229 done_f5_8236_8294 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
