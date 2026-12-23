import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_6554 : p5_6554.accept 5 ⟨⟨35840000000,38400000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6569 : p5_6569.accept 5 ⟨⟨35840000000,38400000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6554_6580 : f5_6554_6580.accept 5 ⟨⟨35840000000,38400000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6554 done_p5_6569 (by decide +kernel)
theorem done_p5_6585 : p5_6585.accept 5 ⟨⟨38400000000,40960000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6600 : p5_6600.accept 5 ⟨⟨38400000000,40960000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6585_6611 : f5_6585_6611.accept 5 ⟨⟨38400000000,40960000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6585 done_p5_6600 (by decide +kernel)
theorem done_f5_6554_6611 : f5_6554_6611.accept 5 ⟨⟨35840000000,40960000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6554_6580 done_f5_6585_6611 (by decide +kernel)
theorem done_p5_6617 : p5_6617.accept 5 ⟨⟨35840000000,38400000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6632 : p5_6632.accept 5 ⟨⟨35840000000,38400000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6617_6643 : f5_6617_6643.accept 5 ⟨⟨35840000000,38400000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6617 done_p5_6632 (by decide +kernel)
theorem done_p5_6648 : p5_6648.accept 5 ⟨⟨38400000000,40960000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6663 : p5_6663.accept 5 ⟨⟨38400000000,40960000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6648_6674 : f5_6648_6674.accept 5 ⟨⟨38400000000,40960000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6648 done_p5_6663 (by decide +kernel)
theorem done_f5_6617_6674 : f5_6617_6674.accept 5 ⟨⟨35840000000,40960000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6617_6643 done_f5_6648_6674 (by decide +kernel)
theorem done_f5_6554_6674 : f5_6554_6674.accept 5 ⟨⟨35840000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_6554_6611 done_f5_6617_6674 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
