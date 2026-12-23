import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_3038 : p5_3038.accept 5 ⟨⟨10240000000,15360000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3059 : p5_3059.accept 5 ⟨⟨10240000000,15360000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3038_3074 : f5_3038_3074.accept 5 ⟨⟨10240000000,15360000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3038 done_p5_3059 (by decide +kernel)
theorem done_p5_3081 : p5_3081.accept 5 ⟨⟨15360000000,17920000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3096 : p5_3096.accept 5 ⟨⟨15360000000,17920000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3081_3107 : f5_3081_3107.accept 5 ⟨⟨15360000000,17920000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3081 done_p5_3096 (by decide +kernel)
theorem done_p5_3111 : p5_3111.accept 5 ⟨⟨17920000000,20480000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3081_3126 : f5_3081_3126.accept 5 ⟨⟨15360000000,20480000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3081_3107 done_p5_3111 (by decide +kernel)
theorem done_p5_3132 : p5_3132.accept 5 ⟨⟨15360000000,17920000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3147 : p5_3147.accept 5 ⟨⟨15360000000,17920000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3132_3156 : f5_3132_3156.accept 5 ⟨⟨15360000000,17920000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3132 done_p5_3147 (by decide +kernel)
theorem done_p5_3161 : p5_3161.accept 5 ⟨⟨17920000000,20480000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3132_3179 : f5_3132_3179.accept 5 ⟨⟨15360000000,20480000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3132_3156 done_p5_3161 (by decide +kernel)
theorem done_f5_3081_3179 : f5_3081_3179.accept 5 ⟨⟨15360000000,20480000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_3081_3126 done_f5_3132_3179 (by decide +kernel)
theorem done_f5_3038_3179 : f5_3038_3179.accept 5 ⟨⟨10240000000,20480000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3038_3074 done_f5_3081_3179 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
