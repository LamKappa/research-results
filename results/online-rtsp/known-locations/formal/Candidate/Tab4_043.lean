import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_5489 : p4_5489.accept 4 ⟨⟨51200000000,53760000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5502 : p4_5502.accept 4 ⟨⟨53760000000,56320000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5489_5513 : f4_5489_5513.accept 4 ⟨⟨51200000000,56320000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5489 done_p4_5502 (by decide +kernel)
theorem done_p4_5518 : p4_5518.accept 4 ⟨⟨51200000000,53760000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5533 : p4_5533.accept 4 ⟨⟨53760000000,56320000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5518_5544 : f4_5518_5544.accept 4 ⟨⟨51200000000,56320000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5518 done_p4_5533 (by decide +kernel)
theorem done_f4_5489_5544 : f4_5489_5544.accept 4 ⟨⟨51200000000,56320000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_5489_5513 done_f4_5518_5544 (by decide +kernel)
theorem done_p4_5550 : p4_5550.accept 4 ⟨⟨56320000000,58880000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5570 : p4_5570.accept 4 ⟨⟨58880000000,61440000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5550_5588 : f4_5550_5588.accept 4 ⟨⟨56320000000,61440000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5550 done_p4_5570 (by decide +kernel)
theorem done_p4_5593 : p4_5593.accept 4 ⟨⟨56320000000,58880000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5611 : p4_5611.accept 4 ⟨⟨58880000000,61440000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5593_5633 : f4_5593_5633.accept 4 ⟨⟨56320000000,61440000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5593 done_p4_5611 (by decide +kernel)
theorem done_f4_5550_5633 : f4_5550_5633.accept 4 ⟨⟨56320000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_5550_5588 done_f4_5593_5633 (by decide +kernel)
theorem done_f4_5489_5633 : f4_5489_5633.accept 4 ⟨⟨51200000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5489_5544 done_f4_5550_5633 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
