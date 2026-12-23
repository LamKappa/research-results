import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_3414 : p5_3414.accept 5 ⟨⟨10240000000,15360000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3429 : p5_3429.accept 5 ⟨⟨10240000000,15360000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3414_3440 : f5_3414_3440.accept 5 ⟨⟨10240000000,15360000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3414 done_p5_3429 (by decide +kernel)
theorem done_p5_3445 : p5_3445.accept 5 ⟨⟨15360000000,20480000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3462 : p5_3462.accept 5 ⟨⟨15360000000,20480000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3445_3473 : f5_3445_3473.accept 5 ⟨⟨15360000000,20480000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3445 done_p5_3462 (by decide +kernel)
theorem done_f5_3414_3473 : f5_3414_3473.accept 5 ⟨⟨10240000000,20480000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3414_3440 done_f5_3445_3473 (by decide +kernel)
theorem done_p5_3479 : p5_3479.accept 5 ⟨⟨10240000000,15360000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3494 : p5_3494.accept 5 ⟨⟨10240000000,15360000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3479_3505 : f5_3479_3505.accept 5 ⟨⟨10240000000,15360000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3479 done_p5_3494 (by decide +kernel)
theorem done_p5_3510 : p5_3510.accept 5 ⟨⟨15360000000,20480000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3525 : p5_3525.accept 5 ⟨⟨15360000000,20480000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3510_3536 : f5_3510_3536.accept 5 ⟨⟨15360000000,20480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3510 done_p5_3525 (by decide +kernel)
theorem done_f5_3479_3536 : f5_3479_3536.accept 5 ⟨⟨10240000000,20480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3479_3505 done_f5_3510_3536 (by decide +kernel)
theorem done_f5_3414_3536 : f5_3414_3536.accept 5 ⟨⟨10240000000,20480000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_3414_3473 done_f5_3479_3536 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
