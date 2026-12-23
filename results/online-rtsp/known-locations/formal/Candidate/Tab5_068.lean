import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_8557 : p5_8557.accept 5 ⟨⟨30720000000,35840000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8572 : p5_8572.accept 5 ⟨⟨30720000000,35840000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8557_8583 : f5_8557_8583.accept 5 ⟨⟨30720000000,35840000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8557 done_p5_8572 (by decide +kernel)
theorem done_p5_8588 : p5_8588.accept 5 ⟨⟨35840000000,40960000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8603 : p5_8603.accept 5 ⟨⟨35840000000,40960000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8588_8614 : f5_8588_8614.accept 5 ⟨⟨35840000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8588 done_p5_8603 (by decide +kernel)
theorem done_f5_8557_8614 : f5_8557_8614.accept 5 ⟨⟨30720000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8557_8583 done_f5_8588_8614 (by decide +kernel)
theorem done_p5_8620 : p5_8620.accept 5 ⟨⟨30720000000,35840000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8635 : p5_8635.accept 5 ⟨⟨30720000000,35840000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8620_8646 : f5_8620_8646.accept 5 ⟨⟨30720000000,35840000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8620 done_p5_8635 (by decide +kernel)
theorem done_p5_8651 : p5_8651.accept 5 ⟨⟨35840000000,40960000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8666 : p5_8666.accept 5 ⟨⟨35840000000,40960000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8651_8677 : f5_8651_8677.accept 5 ⟨⟨35840000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8651 done_p5_8666 (by decide +kernel)
theorem done_f5_8620_8677 : f5_8620_8677.accept 5 ⟨⟨30720000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8620_8646 done_f5_8651_8677 (by decide +kernel)
theorem done_f5_8557_8677 : f5_8557_8677.accept 5 ⟨⟨30720000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_8557_8614 done_f5_8620_8677 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
