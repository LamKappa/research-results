import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_18554 : p5_18554.accept 5 ⟨⟨61440000000,66560000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18569 : p5_18569.accept 5 ⟨⟨61440000000,66560000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18554_18580 : f5_18554_18580.accept 5 ⟨⟨61440000000,66560000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18554 done_p5_18569 (by decide +kernel)
theorem done_p5_18585 : p5_18585.accept 5 ⟨⟨66560000000,71680000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18600 : p5_18600.accept 5 ⟨⟨66560000000,71680000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18585_18611 : f5_18585_18611.accept 5 ⟨⟨66560000000,71680000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18585 done_p5_18600 (by decide +kernel)
theorem done_f5_18554_18611 : f5_18554_18611.accept 5 ⟨⟨61440000000,71680000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18554_18580 done_f5_18585_18611 (by decide +kernel)
theorem done_p5_18617 : p5_18617.accept 5 ⟨⟨61440000000,66560000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18632 : p5_18632.accept 5 ⟨⟨61440000000,66560000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18617_18643 : f5_18617_18643.accept 5 ⟨⟨61440000000,66560000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18617 done_p5_18632 (by decide +kernel)
theorem done_p5_18648 : p5_18648.accept 5 ⟨⟨66560000000,71680000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18663 : p5_18663.accept 5 ⟨⟨66560000000,71680000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18648_18674 : f5_18648_18674.accept 5 ⟨⟨66560000000,71680000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18648 done_p5_18663 (by decide +kernel)
theorem done_f5_18617_18674 : f5_18617_18674.accept 5 ⟨⟨61440000000,71680000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18617_18643 done_f5_18648_18674 (by decide +kernel)
theorem done_f5_18554_18674 : f5_18554_18674.accept 5 ⟨⟨61440000000,71680000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_18554_18611 done_f5_18617_18674 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
