import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_13099 : p4_13099.accept 4 ⟨⟨81920000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13122 : p4_13122.accept 4 ⟨⟨81920000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13099_13145 : f4_13099_13145.accept 4 ⟨⟨81920000000,92160000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_13099 done_p4_13122 (by decide +kernel)
theorem done_p4_13151 : p4_13151.accept 4 ⟨⟨92160000000,97280000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13166 : p4_13166.accept 4 ⟨⟨97280000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13151_13177 : f4_13151_13177.accept 4 ⟨⟨92160000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13151 done_p4_13166 (by decide +kernel)
theorem done_p4_13183 : p4_13183.accept 4 ⟨⟨92160000000,97280000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13205 : p4_13205.accept 4 ⟨⟨97280000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13183_13222 : f4_13183_13222.accept 4 ⟨⟨92160000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13183 done_p4_13205 (by decide +kernel)
theorem done_f4_13151_13222 : f4_13151_13222.accept 4 ⟨⟨92160000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13151_13177 done_f4_13183_13222 (by decide +kernel)
theorem done_f4_13099_13222 : f4_13099_13222.accept 4 ⟨⟨81920000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_13099_13145 done_f4_13151_13222 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
