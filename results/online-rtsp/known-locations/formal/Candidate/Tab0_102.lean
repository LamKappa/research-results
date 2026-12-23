import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_10555 : p0_10555.accept 0 ⟨⟨81920000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10576 : p0_10576.accept 0 ⟨⟨81920000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10555_10587 : f0_10555_10587.accept 0 ⟨⟨81920000000,92160000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10555 done_p0_10576 (by decide +kernel)
theorem done_p0_10593 : p0_10593.accept 0 ⟨⟨92160000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10609 : p0_10609.accept 0 ⟨⟨92160000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10593_10620 : f0_10593_10620.accept 0 ⟨⟨92160000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10593 done_p0_10609 (by decide +kernel)
theorem done_f0_10555_10620 : f0_10555_10620.accept 0 ⟨⟨81920000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10555_10587 done_f0_10593_10620 (by decide +kernel)
theorem done_p0_10626 : p0_10626.accept 0 ⟨⟨81920000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10641 : p0_10641.accept 0 ⟨⟨81920000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10626_10652 : f0_10626_10652.accept 0 ⟨⟨81920000000,92160000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10626 done_p0_10641 (by decide +kernel)
theorem done_p0_10657 : p0_10657.accept 0 ⟨⟨92160000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10672 : p0_10672.accept 0 ⟨⟨92160000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10657_10683 : f0_10657_10683.accept 0 ⟨⟨92160000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10657 done_p0_10672 (by decide +kernel)
theorem done_f0_10626_10683 : f0_10626_10683.accept 0 ⟨⟨81920000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10626_10652 done_f0_10657_10683 (by decide +kernel)
theorem done_f0_10555_10683 : f0_10555_10683.accept 0 ⟨⟨81920000000,102400000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10555_10620 done_f0_10626_10683 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
