import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_3663 : p0_3663.accept 0 ⟨⟨20480000000,25600000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3678 : p0_3678.accept 0 ⟨⟨20480000000,25600000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3663_3687 : f0_3663_3687.accept 0 ⟨⟨20480000000,25600000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3663 done_p0_3678 (by decide +kernel)
theorem done_p0_3692 : p0_3692.accept 0 ⟨⟨25600000000,30720000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3707 : p0_3707.accept 0 ⟨⟨25600000000,30720000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3692_3718 : f0_3692_3718.accept 0 ⟨⟨25600000000,30720000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3692 done_p0_3707 (by decide +kernel)
theorem done_f0_3663_3718 : f0_3663_3718.accept 0 ⟨⟨20480000000,30720000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3663_3687 done_f0_3692_3718 (by decide +kernel)
theorem done_p0_3724 : p0_3724.accept 0 ⟨⟨20480000000,25600000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3745 : p0_3745.accept 0 ⟨⟨25600000000,30720000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3724_3767 : f0_3724_3767.accept 0 ⟨⟨20480000000,30720000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3724 done_p0_3745 (by decide +kernel)
theorem done_f0_3663_3767 : f0_3663_3767.accept 0 ⟨⟨20480000000,30720000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3663_3718 done_f0_3724_3767 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
