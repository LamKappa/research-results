import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_22479 : p4_22479.accept 4 ⟨⟨133120000000,138240000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22504 : p4_22504.accept 4 ⟨⟨133120000000,135680000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22523 : p4_22523.accept 4 ⟨⟨135680000000,138240000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22504_22533 : f4_22504_22533.accept 4 ⟨⟨133120000000,138240000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_22504 done_p4_22523 (by decide +kernel)
theorem done_f4_22479_22533 : f4_22479_22533.accept 4 ⟨⟨133120000000,138240000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22479 done_f4_22504_22533 (by decide +kernel)
theorem done_p4_22538 : p4_22538.accept 4 ⟨⟨138240000000,143360000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22553 : p4_22553.accept 4 ⟨⟨138240000000,140800000000⟩,⟨230400000000,232960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22560 : p4_22560.accept 4 ⟨⟨138240000000,140800000000⟩,⟨232960000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22553_22579 : f4_22553_22579.accept 4 ⟨⟨138240000000,140800000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22553 done_p4_22560 (by decide +kernel)
theorem done_p4_22582 : p4_22582.accept 4 ⟨⟨140800000000,143360000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22553_22588 : f4_22553_22588.accept 4 ⟨⟨138240000000,143360000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22553_22579 done_p4_22582 (by decide +kernel)
theorem done_f4_22538_22588 : f4_22538_22588.accept 4 ⟨⟨138240000000,143360000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22538 done_f4_22553_22588 (by decide +kernel)
theorem done_f4_22479_22588 : f4_22479_22588.accept 4 ⟨⟨133120000000,143360000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22479_22533 done_f4_22538_22588 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
