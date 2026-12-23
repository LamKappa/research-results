import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_14805 : p3_14805.accept 3 ⟨⟨81920000000,102400000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14819 : p3_14819.accept 3 ⟨⟨81920000000,102400000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14805_14829 : f3_14805_14829.accept 3 ⟨⟨81920000000,102400000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14805 done_p3_14819 (by decide +kernel)
theorem done_p3_14834 : p3_14834.accept 3 ⟨⟨102400000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14805_14848 : f3_14805_14848.accept 3 ⟨⟨81920000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14805_14829 done_p3_14834 (by decide +kernel)
theorem done_p3_14854 : p3_14854.accept 3 ⟨⟨81920000000,92160000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14879 : p3_14879.accept 3 ⟨⟨92160000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14854_14902 : f3_14854_14902.accept 3 ⟨⟨81920000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14854 done_p3_14879 (by decide +kernel)
theorem done_p3_14907 : p3_14907.accept 3 ⟨⟨102400000000,112640000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14923 : p3_14923.accept 3 ⟨⟨112640000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14907_14943 : f3_14907_14943.accept 3 ⟨⟨102400000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14907 done_p3_14923 (by decide +kernel)
theorem done_f3_14854_14943 : f3_14854_14943.accept 3 ⟨⟨81920000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14854_14902 done_f3_14907_14943 (by decide +kernel)
theorem done_f3_14805_14943 : f3_14805_14943.accept 3 ⟨⟨81920000000,122880000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14805_14848 done_f3_14854_14943 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
