import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_3835 : p3_3835.accept 3 ⟨⟨20480000000,25600000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3856 : p3_3856.accept 3 ⟨⟨20480000000,25600000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3835_3867 : f3_3835_3867.accept 3 ⟨⟨20480000000,25600000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3835 done_p3_3856 (by decide +kernel)
theorem done_p3_3872 : p3_3872.accept 3 ⟨⟨25600000000,30720000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3887 : p3_3887.accept 3 ⟨⟨25600000000,30720000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3872_3898 : f3_3872_3898.accept 3 ⟨⟨25600000000,30720000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3872 done_p3_3887 (by decide +kernel)
theorem done_f3_3835_3898 : f3_3835_3898.accept 3 ⟨⟨20480000000,30720000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3835_3867 done_f3_3872_3898 (by decide +kernel)
theorem done_p3_3904 : p3_3904.accept 3 ⟨⟨20480000000,25600000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3919 : p3_3919.accept 3 ⟨⟨20480000000,25600000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3904_3930 : f3_3904_3930.accept 3 ⟨⟨20480000000,25600000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3904 done_p3_3919 (by decide +kernel)
theorem done_p3_3935 : p3_3935.accept 3 ⟨⟨25600000000,30720000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3950 : p3_3950.accept 3 ⟨⟨25600000000,30720000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3935_3961 : f3_3935_3961.accept 3 ⟨⟨25600000000,30720000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3935 done_p3_3950 (by decide +kernel)
theorem done_f3_3904_3961 : f3_3904_3961.accept 3 ⟨⟨20480000000,30720000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3904_3930 done_f3_3935_3961 (by decide +kernel)
theorem done_f3_3835_3961 : f3_3835_3961.accept 3 ⟨⟨20480000000,30720000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3835_3898 done_f3_3904_3961 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
