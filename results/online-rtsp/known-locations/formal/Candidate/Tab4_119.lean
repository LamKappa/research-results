import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_15320 : p4_15320.accept 4 ⟨⟨122880000000,133120000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15337 : p4_15337.accept 4 ⟨⟨122880000000,133120000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15320_15350 : f4_15320_15350.accept 4 ⟨⟨122880000000,133120000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15320 done_p4_15337 (by decide +kernel)
theorem done_p4_15356 : p4_15356.accept 4 ⟨⟨133120000000,143360000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15372 : p4_15372.accept 4 ⟨⟨133120000000,143360000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15356_15383 : f4_15356_15383.accept 4 ⟨⟨133120000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15356 done_p4_15372 (by decide +kernel)
theorem done_f4_15320_15383 : f4_15320_15383.accept 4 ⟨⟨122880000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15320_15350 done_f4_15356_15383 (by decide +kernel)
theorem done_p4_15389 : p4_15389.accept 4 ⟨⟨122880000000,133120000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15404 : p4_15404.accept 4 ⟨⟨122880000000,133120000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15389_15417 : f4_15389_15417.accept 4 ⟨⟨122880000000,133120000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15389 done_p4_15404 (by decide +kernel)
theorem done_p4_15422 : p4_15422.accept 4 ⟨⟨133120000000,143360000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15437 : p4_15437.accept 4 ⟨⟨133120000000,143360000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15422_15448 : f4_15422_15448.accept 4 ⟨⟨133120000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15422 done_p4_15437 (by decide +kernel)
theorem done_f4_15389_15448 : f4_15389_15448.accept 4 ⟨⟨122880000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15389_15417 done_f4_15422_15448 (by decide +kernel)
theorem done_f4_15320_15448 : f4_15320_15448.accept 4 ⟨⟨122880000000,143360000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_15320_15383 done_f4_15389_15448 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
