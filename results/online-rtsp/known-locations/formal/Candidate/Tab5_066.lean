import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_8301 : p5_8301.accept 5 ⟨⟨30720000000,35840000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8316 : p5_8316.accept 5 ⟨⟨30720000000,35840000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8301_8327 : f5_8301_8327.accept 5 ⟨⟨30720000000,35840000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8301 done_p5_8316 (by decide +kernel)
theorem done_p5_8332 : p5_8332.accept 5 ⟨⟨35840000000,40960000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8347 : p5_8347.accept 5 ⟨⟨35840000000,40960000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8332_8358 : f5_8332_8358.accept 5 ⟨⟨35840000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8332 done_p5_8347 (by decide +kernel)
theorem done_f5_8301_8358 : f5_8301_8358.accept 5 ⟨⟨30720000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8301_8327 done_f5_8332_8358 (by decide +kernel)
theorem done_p5_8364 : p5_8364.accept 5 ⟨⟨30720000000,35840000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8379 : p5_8379.accept 5 ⟨⟨30720000000,35840000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8364_8390 : f5_8364_8390.accept 5 ⟨⟨30720000000,35840000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8364 done_p5_8379 (by decide +kernel)
theorem done_p5_8395 : p5_8395.accept 5 ⟨⟨35840000000,40960000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8410 : p5_8410.accept 5 ⟨⟨35840000000,40960000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8395_8421 : f5_8395_8421.accept 5 ⟨⟨35840000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8395 done_p5_8410 (by decide +kernel)
theorem done_f5_8364_8421 : f5_8364_8421.accept 5 ⟨⟨30720000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8364_8390 done_f5_8395_8421 (by decide +kernel)
theorem done_f5_8301_8421 : f5_8301_8421.accept 5 ⟨⟨30720000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_8301_8358 done_f5_8364_8421 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
