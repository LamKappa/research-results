import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_4299 : p3_4299.accept 3 ⟨⟨30720000000,35840000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4314 : p3_4314.accept 3 ⟨⟨30720000000,35840000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4299_4325 : f3_4299_4325.accept 3 ⟨⟨30720000000,35840000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4299 done_p3_4314 (by decide +kernel)
theorem done_p3_4330 : p3_4330.accept 3 ⟨⟨35840000000,40960000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4347 : p3_4347.accept 3 ⟨⟨35840000000,40960000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4330_4360 : f3_4330_4360.accept 3 ⟨⟨35840000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4330 done_p3_4347 (by decide +kernel)
theorem done_f3_4299_4360 : f3_4299_4360.accept 3 ⟨⟨30720000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4299_4325 done_f3_4330_4360 (by decide +kernel)
theorem done_p3_4366 : p3_4366.accept 3 ⟨⟨30720000000,35840000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4381 : p3_4381.accept 3 ⟨⟨30720000000,35840000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4366_4392 : f3_4366_4392.accept 3 ⟨⟨30720000000,35840000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4366 done_p3_4381 (by decide +kernel)
theorem done_p3_4397 : p3_4397.accept 3 ⟨⟨35840000000,40960000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4418 : p3_4418.accept 3 ⟨⟨35840000000,40960000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4397_4437 : f3_4397_4437.accept 3 ⟨⟨35840000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4397 done_p3_4418 (by decide +kernel)
theorem done_f3_4366_4437 : f3_4366_4437.accept 3 ⟨⟨30720000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4366_4392 done_f3_4397_4437 (by decide +kernel)
theorem done_f3_4299_4437 : f3_4299_4437.accept 3 ⟨⟨30720000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_4299_4360 done_f3_4366_4437 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
