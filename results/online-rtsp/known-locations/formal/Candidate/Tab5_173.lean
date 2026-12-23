import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_22024 : p5_22024.accept 5 ⟨⟨102400000000,107520000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22039 : p5_22039.accept 5 ⟨⟨102400000000,107520000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22024_22050 : f5_22024_22050.accept 5 ⟨⟨102400000000,107520000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22024 done_p5_22039 (by decide +kernel)
theorem done_p5_22055 : p5_22055.accept 5 ⟨⟨107520000000,112640000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22070 : p5_22070.accept 5 ⟨⟨107520000000,112640000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22055_22081 : f5_22055_22081.accept 5 ⟨⟨107520000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22055 done_p5_22070 (by decide +kernel)
theorem done_f5_22024_22081 : f5_22024_22081.accept 5 ⟨⟨102400000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22024_22050 done_f5_22055_22081 (by decide +kernel)
theorem done_p5_22087 : p5_22087.accept 5 ⟨⟨102400000000,107520000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22102 : p5_22102.accept 5 ⟨⟨102400000000,107520000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22087_22113 : f5_22087_22113.accept 5 ⟨⟨102400000000,107520000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22087 done_p5_22102 (by decide +kernel)
theorem done_p5_22118 : p5_22118.accept 5 ⟨⟨107520000000,112640000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22133 : p5_22133.accept 5 ⟨⟨107520000000,112640000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22118_22148 : f5_22118_22148.accept 5 ⟨⟨107520000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22118 done_p5_22133 (by decide +kernel)
theorem done_f5_22087_22148 : f5_22087_22148.accept 5 ⟨⟨102400000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22087_22113 done_f5_22118_22148 (by decide +kernel)
theorem done_f5_22024_22148 : f5_22024_22148.accept 5 ⟨⟨102400000000,112640000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_22024_22081 done_f5_22087_22148 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
