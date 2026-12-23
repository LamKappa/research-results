import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_10855 : p1_10855.accept 1 ⟨⟨81920000000,87040000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10867 : p1_10867.accept 1 ⟨⟨87040000000,92160000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10855_10884 : f1_10855_10884.accept 1 ⟨⟨81920000000,92160000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10855 done_p1_10867 (by decide +kernel)
theorem done_p1_10889 : p1_10889.accept 1 ⟨⟨81920000000,87040000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10905 : p1_10905.accept 1 ⟨⟨87040000000,92160000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10889_10913 : f1_10889_10913.accept 1 ⟨⟨81920000000,92160000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10889 done_p1_10905 (by decide +kernel)
theorem done_f1_10855_10913 : f1_10855_10913.accept 1 ⟨⟨81920000000,92160000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10855_10884 done_f1_10889_10913 (by decide +kernel)
theorem done_p1_10919 : p1_10919.accept 1 ⟨⟨92160000000,97280000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10938 : p1_10938.accept 1 ⟨⟨97280000000,102400000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10919_10951 : f1_10919_10951.accept 1 ⟨⟨92160000000,102400000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10919 done_p1_10938 (by decide +kernel)
theorem done_p1_10956 : p1_10956.accept 1 ⟨⟨92160000000,102400000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10919_10972 : f1_10919_10972.accept 1 ⟨⟨92160000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10919_10951 done_p1_10956 (by decide +kernel)
theorem done_f1_10855_10972 : f1_10855_10972.accept 1 ⟨⟨81920000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10855_10913 done_f1_10919_10972 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
