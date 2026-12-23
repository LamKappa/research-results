import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_12537 : p1_12537.accept 1 ⟨⟨81920000000,87040000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12558 : p1_12558.accept 1 ⟨⟨81920000000,87040000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12537_12581 : f1_12537_12581.accept 1 ⟨⟨81920000000,87040000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12537 done_p1_12558 (by decide +kernel)
theorem done_p1_12587 : p1_12587.accept 1 ⟨⟨87040000000,89600000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12602 : p1_12602.accept 1 ⟨⟨89600000000,92160000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12587_12625 : f1_12587_12625.accept 1 ⟨⟨87040000000,92160000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12587 done_p1_12602 (by decide +kernel)
theorem done_p1_12630 : p1_12630.accept 1 ⟨⟨87040000000,89600000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12647 : p1_12647.accept 1 ⟨⟨89600000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12630_12658 : f1_12630_12658.accept 1 ⟨⟨87040000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12630 done_p1_12647 (by decide +kernel)
theorem done_f1_12587_12658 : f1_12587_12658.accept 1 ⟨⟨87040000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12587_12625 done_f1_12630_12658 (by decide +kernel)
theorem done_f1_12537_12658 : f1_12537_12658.accept 1 ⟨⟨81920000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12537_12581 done_f1_12587_12658 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
