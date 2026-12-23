import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_3774 : p0_3774.accept 0 ⟨⟨30720000000,35840000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3800 : p0_3800.accept 0 ⟨⟨35840000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3774_3813 : f0_3774_3813.accept 0 ⟨⟨30720000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3774 done_p0_3800 (by decide +kernel)
theorem done_p0_3818 : p0_3818.accept 0 ⟨⟨30720000000,35840000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3840 : p0_3840.accept 0 ⟨⟨35840000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3818_3862 : f0_3818_3862.accept 0 ⟨⟨30720000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3818 done_p0_3840 (by decide +kernel)
theorem done_f0_3774_3862 : f0_3774_3862.accept 0 ⟨⟨30720000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3774_3813 done_f0_3818_3862 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
