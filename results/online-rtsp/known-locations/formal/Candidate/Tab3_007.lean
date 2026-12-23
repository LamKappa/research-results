import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_831 : p3_831.accept 3 ⟨⟨10240000000,15360000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_846 : p3_846.accept 3 ⟨⟨10240000000,15360000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_831_857 : f3_831_857.accept 3 ⟨⟨10240000000,15360000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_831 done_p3_846 (by decide +kernel)
theorem done_p3_862 : p3_862.accept 3 ⟨⟨15360000000,20480000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_877 : p3_877.accept 3 ⟨⟨15360000000,20480000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_862_888 : f3_862_888.accept 3 ⟨⟨15360000000,20480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_862 done_p3_877 (by decide +kernel)
theorem done_f3_831_888 : f3_831_888.accept 3 ⟨⟨10240000000,20480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_831_857 done_f3_862_888 (by decide +kernel)
theorem done_p3_894 : p3_894.accept 3 ⟨⟨10240000000,15360000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_909 : p3_909.accept 3 ⟨⟨10240000000,15360000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_894_920 : f3_894_920.accept 3 ⟨⟨10240000000,15360000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_894 done_p3_909 (by decide +kernel)
theorem done_p3_925 : p3_925.accept 3 ⟨⟨15360000000,20480000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_940 : p3_940.accept 3 ⟨⟨15360000000,20480000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_925_951 : f3_925_951.accept 3 ⟨⟨15360000000,20480000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_925 done_p3_940 (by decide +kernel)
theorem done_f3_894_951 : f3_894_951.accept 3 ⟨⟨10240000000,20480000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_894_920 done_f3_925_951 (by decide +kernel)
theorem done_f3_831_951 : f3_831_951.accept 3 ⟨⟨10240000000,20480000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_831_888 done_f3_894_951 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
