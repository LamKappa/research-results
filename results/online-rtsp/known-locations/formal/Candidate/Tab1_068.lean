import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_8245 : p1_8245.accept 1 ⟨⟨40960000000,46080000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8262 : p1_8262.accept 1 ⟨⟨40960000000,46080000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8245_8275 : f1_8245_8275.accept 1 ⟨⟨40960000000,46080000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8245 done_p1_8262 (by decide +kernel)
theorem done_p1_8280 : p1_8280.accept 1 ⟨⟨46080000000,51200000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8301 : p1_8301.accept 1 ⟨⟨46080000000,51200000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8280_8314 : f1_8280_8314.accept 1 ⟨⟨46080000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8280 done_p1_8301 (by decide +kernel)
theorem done_f1_8245_8314 : f1_8245_8314.accept 1 ⟨⟨40960000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8245_8275 done_f1_8280_8314 (by decide +kernel)
theorem done_p1_8320 : p1_8320.accept 1 ⟨⟨40960000000,46080000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8335 : p1_8335.accept 1 ⟨⟨40960000000,46080000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8320_8346 : f1_8320_8346.accept 1 ⟨⟨40960000000,46080000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8320 done_p1_8335 (by decide +kernel)
theorem done_p1_8351 : p1_8351.accept 1 ⟨⟨46080000000,51200000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8366 : p1_8366.accept 1 ⟨⟨46080000000,51200000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8351_8377 : f1_8351_8377.accept 1 ⟨⟨46080000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8351 done_p1_8366 (by decide +kernel)
theorem done_f1_8320_8377 : f1_8320_8377.accept 1 ⟨⟨40960000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8320_8346 done_f1_8351_8377 (by decide +kernel)
theorem done_f1_8245_8377 : f1_8245_8377.accept 1 ⟨⟨40960000000,51200000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8245_8314 done_f1_8320_8377 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
