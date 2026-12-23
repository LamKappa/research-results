import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7895 : p5_7895.accept 5 ⟨⟨20480000000,23040000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7910 : p5_7910.accept 5 ⟨⟨23040000000,25600000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7895_7919 : f5_7895_7919.accept 5 ⟨⟨20480000000,25600000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_7895 done_p5_7910 (by decide +kernel)
theorem done_p5_7924 : p5_7924.accept 5 ⟨⟨20480000000,25600000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7895_7938 : f5_7895_7938.accept 5 ⟨⟨20480000000,25600000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7895_7919 done_p5_7924 (by decide +kernel)
theorem done_p5_7944 : p5_7944.accept 5 ⟨⟨25600000000,30720000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7960 : p5_7960.accept 5 ⟨⟨25600000000,30720000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7944_7971 : f5_7944_7971.accept 5 ⟨⟨25600000000,30720000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7944 done_p5_7960 (by decide +kernel)
theorem done_f5_7895_7971 : f5_7895_7971.accept 5 ⟨⟨20480000000,30720000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7895_7938 done_f5_7944_7971 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
