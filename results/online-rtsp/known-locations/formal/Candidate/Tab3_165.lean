import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20868 : p3_20868.accept 3 ⟨⟨81920000000,92160000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20883 : p3_20883.accept 3 ⟨⟨81920000000,92160000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20868_20892 : f3_20868_20892.accept 3 ⟨⟨81920000000,92160000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20868 done_p3_20883 (by decide +kernel)
theorem done_p3_20899 : p3_20899.accept 3 ⟨⟨92160000000,97280000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20924 : p3_20924.accept 3 ⟨⟨97280000000,102400000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20899_20942 : f3_20899_20942.accept 3 ⟨⟨92160000000,102400000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20899 done_p3_20924 (by decide +kernel)
theorem done_p3_20946 : p3_20946.accept 3 ⟨⟨92160000000,97280000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20955 : p3_20955.accept 3 ⟨⟨97280000000,102400000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20946_20973 : f3_20946_20973.accept 3 ⟨⟨92160000000,102400000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20946 done_p3_20955 (by decide +kernel)
theorem done_f3_20899_20973 : f3_20899_20973.accept 3 ⟨⟨92160000000,102400000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20899_20942 done_f3_20946_20973 (by decide +kernel)
theorem done_f3_20868_20973 : f3_20868_20973.accept 3 ⟨⟨81920000000,102400000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20868_20892 done_f3_20899_20973 (by decide +kernel)
theorem done_p3_20978 : p3_20978.accept 3 ⟨⟨81920000000,92160000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20992 : p3_20992.accept 3 ⟨⟨81920000000,92160000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20978_21003 : f3_20978_21003.accept 3 ⟨⟨81920000000,92160000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20978 done_p3_20992 (by decide +kernel)
theorem done_p3_21008 : p3_21008.accept 3 ⟨⟨92160000000,102400000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21023 : p3_21023.accept 3 ⟨⟨92160000000,102400000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21008_21034 : f3_21008_21034.accept 3 ⟨⟨92160000000,102400000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21008 done_p3_21023 (by decide +kernel)
theorem done_f3_20978_21034 : f3_20978_21034.accept 3 ⟨⟨81920000000,102400000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20978_21003 done_f3_21008_21034 (by decide +kernel)
theorem done_f3_20868_21034 : f3_20868_21034.accept 3 ⟨⟨81920000000,102400000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20868_20973 done_f3_20978_21034 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
