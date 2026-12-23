import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4055 : p5_4055.accept 5 ⟨⟨10240000000,15360000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4070 : p5_4070.accept 5 ⟨⟨10240000000,15360000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4055_4081 : f5_4055_4081.accept 5 ⟨⟨10240000000,15360000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4055 done_p5_4070 (by decide +kernel)
theorem done_p5_4086 : p5_4086.accept 5 ⟨⟨15360000000,20480000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4101 : p5_4101.accept 5 ⟨⟨15360000000,20480000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4086_4112 : f5_4086_4112.accept 5 ⟨⟨15360000000,20480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4086 done_p5_4101 (by decide +kernel)
theorem done_f5_4055_4112 : f5_4055_4112.accept 5 ⟨⟨10240000000,20480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4055_4081 done_f5_4086_4112 (by decide +kernel)
theorem done_p5_4118 : p5_4118.accept 5 ⟨⟨10240000000,15360000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4133 : p5_4133.accept 5 ⟨⟨10240000000,15360000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4118_4144 : f5_4118_4144.accept 5 ⟨⟨10240000000,15360000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4118 done_p5_4133 (by decide +kernel)
theorem done_p5_4149 : p5_4149.accept 5 ⟨⟨15360000000,20480000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4164 : p5_4164.accept 5 ⟨⟨15360000000,20480000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4149_4175 : f5_4149_4175.accept 5 ⟨⟨15360000000,20480000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4149 done_p5_4164 (by decide +kernel)
theorem done_f5_4118_4175 : f5_4118_4175.accept 5 ⟨⟨10240000000,20480000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4118_4144 done_f5_4149_4175 (by decide +kernel)
theorem done_f5_4055_4175 : f5_4055_4175.accept 5 ⟨⟨10240000000,20480000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4055_4112 done_f5_4118_4175 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
