import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_8430 : p5_8430.accept 5 ⟨⟨20480000000,25600000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8445 : p5_8445.accept 5 ⟨⟨20480000000,25600000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8430_8456 : f5_8430_8456.accept 5 ⟨⟨20480000000,25600000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8430 done_p5_8445 (by decide +kernel)
theorem done_p5_8461 : p5_8461.accept 5 ⟨⟨25600000000,30720000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8476 : p5_8476.accept 5 ⟨⟨25600000000,30720000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8461_8487 : f5_8461_8487.accept 5 ⟨⟨25600000000,30720000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8461 done_p5_8476 (by decide +kernel)
theorem done_f5_8430_8487 : f5_8430_8487.accept 5 ⟨⟨20480000000,30720000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8430_8456 done_f5_8461_8487 (by decide +kernel)
theorem done_p5_8493 : p5_8493.accept 5 ⟨⟨20480000000,25600000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8508 : p5_8508.accept 5 ⟨⟨20480000000,25600000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8493_8519 : f5_8493_8519.accept 5 ⟨⟨20480000000,25600000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8493 done_p5_8508 (by decide +kernel)
theorem done_p5_8524 : p5_8524.accept 5 ⟨⟨25600000000,30720000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8539 : p5_8539.accept 5 ⟨⟨25600000000,30720000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8524_8550 : f5_8524_8550.accept 5 ⟨⟨25600000000,30720000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8524 done_p5_8539 (by decide +kernel)
theorem done_f5_8493_8550 : f5_8493_8550.accept 5 ⟨⟨20480000000,30720000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8493_8519 done_f5_8524_8550 (by decide +kernel)
theorem done_f5_8430_8550 : f5_8430_8550.accept 5 ⟨⟨20480000000,30720000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_8430_8487 done_f5_8493_8550 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
