import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_2418 : p4_2418.accept 4 ⟨⟨40960000000,43520000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2434 : p4_2434.accept 4 ⟨⟨43520000000,46080000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2418_2454 : f4_2418_2454.accept 4 ⟨⟨40960000000,46080000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2418 done_p4_2434 (by decide +kernel)
theorem done_p4_2458 : p4_2458.accept 4 ⟨⟨40960000000,46080000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2418_2473 : f4_2418_2473.accept 4 ⟨⟨40960000000,46080000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2418_2454 done_p4_2458 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
