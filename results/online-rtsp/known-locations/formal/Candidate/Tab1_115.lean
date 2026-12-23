import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_13970 : p1_13970.accept 1 ⟨⟨81920000000,92160000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13980 : p1_13980.accept 1 ⟨⟨81920000000,92160000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13970_13995 : f1_13970_13995.accept 1 ⟨⟨81920000000,92160000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13970 done_p1_13980 (by decide +kernel)
theorem done_p1_13999 : p1_13999.accept 1 ⟨⟨92160000000,102400000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13970_14016 : f1_13970_14016.accept 1 ⟨⟨81920000000,102400000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13970_13995 done_p1_13999 (by decide +kernel)
theorem done_p1_14022 : p1_14022.accept 1 ⟨⟨81920000000,92160000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14041 : p1_14041.accept 1 ⟨⟨81920000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14022_14050 : f1_14022_14050.accept 1 ⟨⟨81920000000,92160000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14022 done_p1_14041 (by decide +kernel)
theorem done_p1_14055 : p1_14055.accept 1 ⟨⟨92160000000,102400000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14070 : p1_14070.accept 1 ⟨⟨92160000000,102400000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14055_14081 : f1_14055_14081.accept 1 ⟨⟨92160000000,102400000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14055 done_p1_14070 (by decide +kernel)
theorem done_f1_14022_14081 : f1_14022_14081.accept 1 ⟨⟨81920000000,102400000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14022_14050 done_f1_14055_14081 (by decide +kernel)
theorem done_f1_13970_14081 : f1_13970_14081.accept 1 ⟨⟨81920000000,102400000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13970_14016 done_f1_14022_14081 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
