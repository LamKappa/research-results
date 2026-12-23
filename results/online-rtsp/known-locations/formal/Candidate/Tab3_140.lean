import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17891 : p3_17891.accept 3 ⟨⟨122880000000,133120000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17919 : p3_17919.accept 3 ⟨⟨133120000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17891_17935 : f3_17891_17935.accept 3 ⟨⟨122880000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17891 done_p3_17919 (by decide +kernel)
theorem done_p3_17941 : p3_17941.accept 3 ⟨⟨122880000000,133120000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17958 : p3_17958.accept 3 ⟨⟨122880000000,133120000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17941_17971 : f3_17941_17971.accept 3 ⟨⟨122880000000,133120000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17941 done_p3_17958 (by decide +kernel)
theorem done_p3_17975 : p3_17975.accept 3 ⟨⟨133120000000,143360000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17988 : p3_17988.accept 3 ⟨⟨133120000000,143360000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17975_18010 : f3_17975_18010.accept 3 ⟨⟨133120000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17975 done_p3_17988 (by decide +kernel)
theorem done_f3_17941_18010 : f3_17941_18010.accept 3 ⟨⟨122880000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17941_17971 done_f3_17975_18010 (by decide +kernel)
theorem done_f3_17891_18010 : f3_17891_18010.accept 3 ⟨⟨122880000000,143360000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17891_17935 done_f3_17941_18010 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
