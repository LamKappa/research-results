import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_13662 : p1_13662.accept 1 ⟨⟨122880000000,133120000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13673 : p1_13673.accept 1 ⟨⟨122880000000,133120000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13662_13686 : f1_13662_13686.accept 1 ⟨⟨122880000000,133120000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13662 done_p1_13673 (by decide +kernel)
theorem done_p1_13690 : p1_13690.accept 1 ⟨⟨133120000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13662_13707 : f1_13662_13707.accept 1 ⟨⟨122880000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13662_13686 done_p1_13690 (by decide +kernel)
theorem done_p1_13713 : p1_13713.accept 1 ⟨⟨122880000000,133120000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13736 : p1_13736.accept 1 ⟨⟨122880000000,133120000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13713_13747 : f1_13713_13747.accept 1 ⟨⟨122880000000,133120000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13713 done_p1_13736 (by decide +kernel)
theorem done_p1_13754 : p1_13754.accept 1 ⟨⟨133120000000,143360000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13778 : p1_13778.accept 1 ⟨⟨133120000000,143360000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13754_13792 : f1_13754_13792.accept 1 ⟨⟨133120000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13754 done_p1_13778 (by decide +kernel)
theorem done_f1_13713_13792 : f1_13713_13792.accept 1 ⟨⟨122880000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13713_13747 done_f1_13754_13792 (by decide +kernel)
theorem done_f1_13662_13792 : f1_13662_13792.accept 1 ⟨⟨122880000000,143360000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13662_13707 done_f1_13713_13792 (by decide +kernel)
theorem done_p1_13797 : p1_13797.accept 1 ⟨⟨143360000000,163840000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13818 : p1_13818.accept 1 ⟨⟨143360000000,153600000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13833 : p1_13833.accept 1 ⟨⟨143360000000,153600000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13818_13844 : f1_13818_13844.accept 1 ⟨⟨143360000000,153600000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13818 done_p1_13833 (by decide +kernel)
theorem done_p1_13845 : p1_13845.accept 1 ⟨⟨153600000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13818_13845 : f1_13818_13845.accept 1 ⟨⟨143360000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13818_13844 done_p1_13845 (by decide +kernel)
theorem done_f1_13797_13845 : f1_13797_13845.accept 1 ⟨⟨143360000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13797 done_f1_13818_13845 (by decide +kernel)
theorem done_f1_13662_13845 : f1_13662_13845.accept 1 ⟨⟨122880000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13662_13792 done_f1_13797_13845 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
