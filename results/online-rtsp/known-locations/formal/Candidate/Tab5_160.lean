import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_20428 : p5_20428.accept 5 ⟨⟨102400000000,112640000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20439 : p5_20439.accept 5 ⟨⟨102400000000,112640000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20428_20454 : f5_20428_20454.accept 5 ⟨⟨102400000000,112640000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20428 done_p5_20439 (by decide +kernel)
theorem done_p5_20455 : p5_20455.accept 5 ⟨⟨112640000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20428_20455 : f5_20428_20455.accept 5 ⟨⟨102400000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20428_20454 done_p5_20455 (by decide +kernel)
theorem done_p5_20463 : p5_20463.accept 5 ⟨⟨102400000000,112640000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20488 : p5_20488.accept 5 ⟨⟨102400000000,107520000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20503 : p5_20503.accept 5 ⟨⟨102400000000,107520000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20488_20514 : f5_20488_20514.accept 5 ⟨⟨102400000000,107520000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20488 done_p5_20503 (by decide +kernel)
theorem done_p5_20517 : p5_20517.accept 5 ⟨⟨107520000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20488_20521 : f5_20488_20521.accept 5 ⟨⟨102400000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20488_20514 done_p5_20517 (by decide +kernel)
theorem done_f5_20463_20521 : f5_20463_20521.accept 5 ⟨⟨102400000000,112640000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20463 done_f5_20488_20521 (by decide +kernel)
theorem done_p5_20523 : p5_20523.accept 5 ⟨⟨112640000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20463_20526 : f5_20463_20526.accept 5 ⟨⟨102400000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20463_20521 done_p5_20523 (by decide +kernel)
theorem done_f5_20428_20526 : f5_20428_20526.accept 5 ⟨⟨102400000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20428_20455 done_f5_20463_20526 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
