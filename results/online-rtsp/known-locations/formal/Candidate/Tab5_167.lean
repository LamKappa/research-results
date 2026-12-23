import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_21219 : p5_21219.accept 5 ⟨⟨102400000000,107520000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21234 : p5_21234.accept 5 ⟨⟨102400000000,107520000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21219_21243 : f5_21219_21243.accept 5 ⟨⟨102400000000,107520000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21219 done_p5_21234 (by decide +kernel)
theorem done_p5_21248 : p5_21248.accept 5 ⟨⟨107520000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21219_21268 : f5_21219_21268.accept 5 ⟨⟨102400000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21219_21243 done_p5_21248 (by decide +kernel)
theorem done_p5_21274 : p5_21274.accept 5 ⟨⟨102400000000,107520000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21287 : p5_21287.accept 5 ⟨⟨102400000000,107520000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21274_21298 : f5_21274_21298.accept 5 ⟨⟨102400000000,107520000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21274 done_p5_21287 (by decide +kernel)
theorem done_p5_21302 : p5_21302.accept 5 ⟨⟨107520000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21274_21325 : f5_21274_21325.accept 5 ⟨⟨102400000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21274_21298 done_p5_21302 (by decide +kernel)
theorem done_f5_21219_21325 : f5_21219_21325.accept 5 ⟨⟨102400000000,112640000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_21219_21268 done_f5_21274_21325 (by decide +kernel)
theorem done_p5_21328 : p5_21328.accept 5 ⟨⟨112640000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21219_21338 : f5_21219_21338.accept 5 ⟨⟨102400000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21219_21325 done_p5_21328 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
