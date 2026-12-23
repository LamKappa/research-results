import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_3186 : p5_3186.accept 5 ⟨⟨10240000000,15360000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3201 : p5_3201.accept 5 ⟨⟨10240000000,15360000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3186_3212 : f5_3186_3212.accept 5 ⟨⟨10240000000,15360000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3186 done_p5_3201 (by decide +kernel)
theorem done_p5_3219 : p5_3219.accept 5 ⟨⟨15360000000,17920000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3234 : p5_3234.accept 5 ⟨⟨15360000000,17920000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3219_3245 : f5_3219_3245.accept 5 ⟨⟨15360000000,17920000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3219 done_p5_3234 (by decide +kernel)
theorem done_p5_3250 : p5_3250.accept 5 ⟨⟨17920000000,20480000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3219_3272 : f5_3219_3272.accept 5 ⟨⟨15360000000,20480000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3219_3245 done_p5_3250 (by decide +kernel)
theorem done_p5_3278 : p5_3278.accept 5 ⟨⟨15360000000,17920000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3293 : p5_3293.accept 5 ⟨⟨15360000000,17920000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3278_3302 : f5_3278_3302.accept 5 ⟨⟨15360000000,17920000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3278 done_p5_3293 (by decide +kernel)
theorem done_p5_3307 : p5_3307.accept 5 ⟨⟨17920000000,20480000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3278_3319 : f5_3278_3319.accept 5 ⟨⟨15360000000,20480000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3278_3302 done_p5_3307 (by decide +kernel)
theorem done_f5_3219_3319 : f5_3219_3319.accept 5 ⟨⟨15360000000,20480000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_3219_3272 done_f5_3278_3319 (by decide +kernel)
theorem done_f5_3186_3319 : f5_3186_3319.accept 5 ⟨⟨10240000000,20480000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3186_3212 done_f5_3219_3319 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
