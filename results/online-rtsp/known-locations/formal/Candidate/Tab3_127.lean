import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_16392 : p3_16392.accept 3 ⟨⟨81920000000,87040000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16407 : p3_16407.accept 3 ⟨⟨81920000000,87040000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16392_16418 : f3_16392_16418.accept 3 ⟨⟨81920000000,87040000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16392 done_p3_16407 (by decide +kernel)
theorem done_p3_16423 : p3_16423.accept 3 ⟨⟨87040000000,92160000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16440 : p3_16440.accept 3 ⟨⟨87040000000,92160000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16423_16453 : f3_16423_16453.accept 3 ⟨⟨87040000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16423 done_p3_16440 (by decide +kernel)
theorem done_f3_16392_16453 : f3_16392_16453.accept 3 ⟨⟨81920000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16392_16418 done_f3_16423_16453 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
