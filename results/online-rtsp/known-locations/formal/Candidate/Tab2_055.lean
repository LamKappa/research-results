import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_6206 : p2_6206.accept 2 ⟨⟨81920000000,84480000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6227 : p2_6227.accept 2 ⟨⟨84480000000,87040000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6206_6248 : f2_6206_6248.accept 2 ⟨⟨81920000000,87040000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6206 done_p2_6227 (by decide +kernel)
theorem done_p2_6254 : p2_6254.accept 2 ⟨⟨81920000000,84480000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6269 : p2_6269.accept 2 ⟨⟨81920000000,84480000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6254_6278 : f2_6254_6278.accept 2 ⟨⟨81920000000,84480000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6254 done_p2_6269 (by decide +kernel)
theorem done_p2_6283 : p2_6283.accept 2 ⟨⟨84480000000,87040000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6298 : p2_6298.accept 2 ⟨⟨84480000000,87040000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6283_6309 : f2_6283_6309.accept 2 ⟨⟨84480000000,87040000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6283 done_p2_6298 (by decide +kernel)
theorem done_f2_6254_6309 : f2_6254_6309.accept 2 ⟨⟨81920000000,87040000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6254_6278 done_f2_6283_6309 (by decide +kernel)
theorem done_f2_6206_6309 : f2_6206_6309.accept 2 ⟨⟨81920000000,87040000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6206_6248 done_f2_6254_6309 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
