import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_23645 : p5_23645.accept 5 ⟨⟨81920000000,87040000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23660 : p5_23660.accept 5 ⟨⟨81920000000,87040000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23645_23671 : f5_23645_23671.accept 5 ⟨⟨81920000000,87040000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23645 done_p5_23660 (by decide +kernel)
theorem done_p5_23676 : p5_23676.accept 5 ⟨⟨87040000000,92160000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23691 : p5_23691.accept 5 ⟨⟨87040000000,92160000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23676_23702 : f5_23676_23702.accept 5 ⟨⟨87040000000,92160000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23676 done_p5_23691 (by decide +kernel)
theorem done_f5_23645_23702 : f5_23645_23702.accept 5 ⟨⟨81920000000,92160000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23645_23671 done_f5_23676_23702 (by decide +kernel)
theorem done_p5_23708 : p5_23708.accept 5 ⟨⟨81920000000,87040000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23723 : p5_23723.accept 5 ⟨⟨81920000000,87040000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23708_23734 : f5_23708_23734.accept 5 ⟨⟨81920000000,87040000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23708 done_p5_23723 (by decide +kernel)
theorem done_p5_23739 : p5_23739.accept 5 ⟨⟨87040000000,92160000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23754 : p5_23754.accept 5 ⟨⟨87040000000,92160000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23739_23765 : f5_23739_23765.accept 5 ⟨⟨87040000000,92160000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23739 done_p5_23754 (by decide +kernel)
theorem done_f5_23708_23765 : f5_23708_23765.accept 5 ⟨⟨81920000000,92160000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23708_23734 done_f5_23739_23765 (by decide +kernel)
theorem done_f5_23645_23765 : f5_23645_23765.accept 5 ⟨⟨81920000000,92160000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_23645_23702 done_f5_23708_23765 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
