import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_6449 : p3_6449.accept 3 ⟨⟨40960000000,51200000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6462 : p3_6462.accept 3 ⟨⟨40960000000,51200000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6449_6473 : f3_6449_6473.accept 3 ⟨⟨40960000000,51200000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6449 done_p3_6462 (by decide +kernel)
theorem done_p3_6477 : p3_6477.accept 3 ⟨⟨51200000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6449_6488 : f3_6449_6488.accept 3 ⟨⟨40960000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6449_6473 done_p3_6477 (by decide +kernel)
theorem done_p3_6493 : p3_6493.accept 3 ⟨⟨40960000000,51200000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6508 : p3_6508.accept 3 ⟨⟨51200000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6493_6519 : f3_6493_6519.accept 3 ⟨⟨40960000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6493 done_p3_6508 (by decide +kernel)
theorem done_f3_6449_6519 : f3_6449_6519.accept 3 ⟨⟨40960000000,61440000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6449_6488 done_f3_6493_6519 (by decide +kernel)
theorem done_p3_6524 : p3_6524.accept 3 ⟨⟨61440000000,81920000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6540 : p3_6540.accept 3 ⟨⟨61440000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6524_6556 : f3_6524_6556.accept 3 ⟨⟨61440000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6524 done_p3_6540 (by decide +kernel)
theorem done_f3_6449_6556 : f3_6449_6556.accept 3 ⟨⟨40960000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6449_6519 done_f3_6524_6556 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
