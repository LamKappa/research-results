import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_13417 : p1_13417.accept 1 ⟨⟨81920000000,87040000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13427 : p1_13427.accept 1 ⟨⟨87040000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13417_13442 : f1_13417_13442.accept 1 ⟨⟨81920000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13417 done_p1_13427 (by decide +kernel)
theorem done_p1_13446 : p1_13446.accept 1 ⟨⟨81920000000,92160000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13417_13465 : f1_13417_13465.accept 1 ⟨⟨81920000000,92160000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13417_13442 done_p1_13446 (by decide +kernel)
theorem done_p1_13471 : p1_13471.accept 1 ⟨⟨92160000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13493 : p1_13493.accept 1 ⟨⟨92160000000,102400000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13471_13516 : f1_13471_13516.accept 1 ⟨⟨92160000000,102400000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13471 done_p1_13493 (by decide +kernel)
theorem done_f1_13417_13516 : f1_13417_13516.accept 1 ⟨⟨81920000000,102400000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13417_13465 done_f1_13471_13516 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
