import Candidate.Sheet0_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8545 : p0_8545.accept 0 ⟨⟨81920000000,92160000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8572 : p0_8572.accept 0 ⟨⟨92160000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8545_8592 : f0_8545_8592.accept 0 ⟨⟨81920000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8545 done_p0_8572 (by decide +kernel)
theorem done_p0_8598 : p0_8598.accept 0 ⟨⟨102400000000,112640000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8619 : p0_8619.accept 0 ⟨⟨112640000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8598_8639 : f0_8598_8639.accept 0 ⟨⟨102400000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8598 done_p0_8619 (by decide +kernel)
theorem done_f0_8545_8639 : f0_8545_8639.accept 0 ⟨⟨81920000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8545_8592 done_f0_8598_8639 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
