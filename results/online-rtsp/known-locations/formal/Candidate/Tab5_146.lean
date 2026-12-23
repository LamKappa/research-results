import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_18681 : p5_18681.accept 5 ⟨⟨71680000000,76800000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18696 : p5_18696.accept 5 ⟨⟨71680000000,76800000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18681_18707 : f5_18681_18707.accept 5 ⟨⟨71680000000,76800000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18681 done_p5_18696 (by decide +kernel)
theorem done_p5_18712 : p5_18712.accept 5 ⟨⟨76800000000,81920000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18727 : p5_18727.accept 5 ⟨⟨76800000000,81920000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18712_18738 : f5_18712_18738.accept 5 ⟨⟨76800000000,81920000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18712 done_p5_18727 (by decide +kernel)
theorem done_f5_18681_18738 : f5_18681_18738.accept 5 ⟨⟨71680000000,81920000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18681_18707 done_f5_18712_18738 (by decide +kernel)
theorem done_p5_18744 : p5_18744.accept 5 ⟨⟨71680000000,76800000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18759 : p5_18759.accept 5 ⟨⟨71680000000,76800000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18744_18770 : f5_18744_18770.accept 5 ⟨⟨71680000000,76800000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18744 done_p5_18759 (by decide +kernel)
theorem done_p5_18775 : p5_18775.accept 5 ⟨⟨76800000000,81920000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18790 : p5_18790.accept 5 ⟨⟨76800000000,81920000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18775_18801 : f5_18775_18801.accept 5 ⟨⟨76800000000,81920000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18775 done_p5_18790 (by decide +kernel)
theorem done_f5_18744_18801 : f5_18744_18801.accept 5 ⟨⟨71680000000,81920000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18744_18770 done_f5_18775_18801 (by decide +kernel)
theorem done_f5_18681_18801 : f5_18681_18801.accept 5 ⟨⟨71680000000,81920000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_18681_18738 done_f5_18744_18801 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
