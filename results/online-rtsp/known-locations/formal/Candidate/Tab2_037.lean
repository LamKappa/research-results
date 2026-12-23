import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4240 : p2_4240.accept 2 ⟨⟨102400000000,107520000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4253 : p2_4253.accept 2 ⟨⟨102400000000,107520000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4240_4277 : f2_4240_4277.accept 2 ⟨⟨102400000000,107520000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4240 done_p2_4253 (by decide +kernel)
theorem done_p2_4283 : p2_4283.accept 2 ⟨⟨107520000000,110080000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4311 : p2_4311.accept 2 ⟨⟨110080000000,112640000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4339 : p2_4339.accept 2 ⟨⟨110080000000,112640000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4311_4351 : f2_4311_4351.accept 2 ⟨⟨110080000000,112640000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4311 done_p2_4339 (by decide +kernel)
theorem done_f2_4283_4351 : f2_4283_4351.accept 2 ⟨⟨107520000000,112640000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4283 done_f2_4311_4351 (by decide +kernel)
theorem done_p2_4357 : p2_4357.accept 2 ⟨⟨107520000000,110080000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4378 : p2_4378.accept 2 ⟨⟨110080000000,112640000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4357_4382 : f2_4357_4382.accept 2 ⟨⟨107520000000,112640000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4357 done_p2_4378 (by decide +kernel)
theorem done_f2_4283_4382 : f2_4283_4382.accept 2 ⟨⟨107520000000,112640000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4283_4351 done_f2_4357_4382 (by decide +kernel)
theorem done_f2_4240_4382 : f2_4240_4382.accept 2 ⟨⟨102400000000,112640000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4240_4277 done_f2_4283_4382 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
