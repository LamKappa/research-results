import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4074 : p2_4074.accept 2 ⟨⟨81920000000,92160000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4096 : p2_4096.accept 2 ⟨⟨81920000000,87040000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4110 : p2_4110.accept 2 ⟨⟨81920000000,87040000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4096_4120 : f2_4096_4120.accept 2 ⟨⟨81920000000,87040000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4096 done_p2_4110 (by decide +kernel)
theorem done_p2_4124 : p2_4124.accept 2 ⟨⟨87040000000,92160000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4096_4137 : f2_4096_4137.accept 2 ⟨⟨81920000000,92160000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4096_4120 done_p2_4124 (by decide +kernel)
theorem done_f2_4074_4137 : f2_4074_4137.accept 2 ⟨⟨81920000000,92160000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4074 done_f2_4096_4137 (by decide +kernel)
theorem done_p2_4141 : p2_4141.accept 2 ⟨⟨92160000000,102400000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4155 : p2_4155.accept 2 ⟨⟨92160000000,102400000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4141_4174 : f2_4141_4174.accept 2 ⟨⟨92160000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4141 done_p2_4155 (by decide +kernel)
theorem done_f2_4074_4174 : f2_4074_4174.accept 2 ⟨⟨81920000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4074_4137 done_f2_4141_4174 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
