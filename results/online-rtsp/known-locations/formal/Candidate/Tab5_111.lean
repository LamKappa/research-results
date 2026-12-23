import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_14194 : p5_14194.accept 5 ⟨⟨40960000000,46080000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14209 : p5_14209.accept 5 ⟨⟨40960000000,46080000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14194_14220 : f5_14194_14220.accept 5 ⟨⟨40960000000,46080000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14194 done_p5_14209 (by decide +kernel)
theorem done_p5_14225 : p5_14225.accept 5 ⟨⟨46080000000,51200000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14248 : p5_14248.accept 5 ⟨⟨46080000000,51200000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14225_14259 : f5_14225_14259.accept 5 ⟨⟨46080000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14225 done_p5_14248 (by decide +kernel)
theorem done_f5_14194_14259 : f5_14194_14259.accept 5 ⟨⟨40960000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14194_14220 done_f5_14225_14259 (by decide +kernel)
theorem done_p5_14265 : p5_14265.accept 5 ⟨⟨40960000000,46080000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14280 : p5_14280.accept 5 ⟨⟨40960000000,46080000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14265_14291 : f5_14265_14291.accept 5 ⟨⟨40960000000,46080000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14265 done_p5_14280 (by decide +kernel)
theorem done_p5_14296 : p5_14296.accept 5 ⟨⟨46080000000,51200000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14311 : p5_14311.accept 5 ⟨⟨46080000000,51200000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14296_14322 : f5_14296_14322.accept 5 ⟨⟨46080000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14296 done_p5_14311 (by decide +kernel)
theorem done_f5_14265_14322 : f5_14265_14322.accept 5 ⟨⟨40960000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14265_14291 done_f5_14296_14322 (by decide +kernel)
theorem done_f5_14194_14322 : f5_14194_14322.accept 5 ⟨⟨40960000000,51200000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14194_14259 done_f5_14265_14322 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
