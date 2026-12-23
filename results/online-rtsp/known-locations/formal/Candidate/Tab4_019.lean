import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_2479 : p4_2479.accept 4 ⟨⟨46080000000,48640000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2491 : p4_2491.accept 4 ⟨⟨46080000000,48640000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2479_2508 : f4_2479_2508.accept 4 ⟨⟨46080000000,48640000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2479 done_p4_2491 (by decide +kernel)
theorem done_p4_2511 : p4_2511.accept 4 ⟨⟨48640000000,51200000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2479_2531 : f4_2479_2531.accept 4 ⟨⟨46080000000,51200000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2479_2508 done_p4_2511 (by decide +kernel)
theorem done_p4_2537 : p4_2537.accept 4 ⟨⟨46080000000,48640000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2561 : p4_2561.accept 4 ⟨⟨46080000000,48640000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2537_2569 : f4_2537_2569.accept 4 ⟨⟨46080000000,48640000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2537 done_p4_2561 (by decide +kernel)
theorem done_p4_2573 : p4_2573.accept 4 ⟨⟨48640000000,51200000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2585 : p4_2585.accept 4 ⟨⟨48640000000,49920000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2601 : p4_2601.accept 4 ⟨⟨49920000000,51200000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2585_2620 : f4_2585_2620.accept 4 ⟨⟨48640000000,51200000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2585 done_p4_2601 (by decide +kernel)
theorem done_f4_2573_2620 : f4_2573_2620.accept 4 ⟨⟨48640000000,51200000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2573 done_f4_2585_2620 (by decide +kernel)
theorem done_f4_2537_2620 : f4_2537_2620.accept 4 ⟨⟨46080000000,51200000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2537_2569 done_f4_2573_2620 (by decide +kernel)
theorem done_f4_2479_2620 : f4_2479_2620.accept 4 ⟨⟨46080000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2479_2531 done_f4_2537_2620 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
