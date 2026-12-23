import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_2857 : p5_2857.accept 5 ⟨⟨10240000000,15360000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2884 : p5_2884.accept 5 ⟨⟨10240000000,15360000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2857_2907 : f5_2857_2907.accept 5 ⟨⟨10240000000,15360000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2857 done_p5_2884 (by decide +kernel)
theorem done_p5_2914 : p5_2914.accept 5 ⟨⟨15360000000,17920000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2929 : p5_2929.accept 5 ⟨⟨15360000000,17920000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2914_2940 : f5_2914_2940.accept 5 ⟨⟨15360000000,17920000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2914 done_p5_2929 (by decide +kernel)
theorem done_p5_2945 : p5_2945.accept 5 ⟨⟨17920000000,20480000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2960 : p5_2960.accept 5 ⟨⟨17920000000,20480000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2945_2971 : f5_2945_2971.accept 5 ⟨⟨17920000000,20480000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2945 done_p5_2960 (by decide +kernel)
theorem done_f5_2914_2971 : f5_2914_2971.accept 5 ⟨⟨15360000000,20480000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2914_2940 done_f5_2945_2971 (by decide +kernel)
theorem done_p5_2977 : p5_2977.accept 5 ⟨⟨15360000000,17920000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2992 : p5_2992.accept 5 ⟨⟨15360000000,17920000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2977_3003 : f5_2977_3003.accept 5 ⟨⟨15360000000,17920000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2977 done_p5_2992 (by decide +kernel)
theorem done_p5_3008 : p5_3008.accept 5 ⟨⟨17920000000,20480000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3023 : p5_3023.accept 5 ⟨⟨17920000000,20480000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3008_3032 : f5_3008_3032.accept 5 ⟨⟨17920000000,20480000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3008 done_p5_3023 (by decide +kernel)
theorem done_f5_2977_3032 : f5_2977_3032.accept 5 ⟨⟨15360000000,20480000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2977_3003 done_f5_3008_3032 (by decide +kernel)
theorem done_f5_2914_3032 : f5_2914_3032.accept 5 ⟨⟨15360000000,20480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2914_2971 done_f5_2977_3032 (by decide +kernel)
theorem done_f5_2857_3032 : f5_2857_3032.accept 5 ⟨⟨10240000000,20480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2857_2907 done_f5_2914_3032 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
