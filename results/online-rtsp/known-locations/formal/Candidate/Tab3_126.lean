import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_16267 : p3_16267.accept 3 ⟨⟨81920000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16283 : p3_16283.accept 3 ⟨⟨81920000000,87040000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16301 : p3_16301.accept 3 ⟨⟨87040000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16283_16313 : f3_16283_16313.accept 3 ⟨⟨81920000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16283 done_p3_16301 (by decide +kernel)
theorem done_f3_16267_16313 : f3_16267_16313.accept 3 ⟨⟨81920000000,92160000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16267 done_f3_16283_16313 (by decide +kernel)
theorem done_p3_16318 : p3_16318.accept 3 ⟨⟨92160000000,97280000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16333 : p3_16333.accept 3 ⟨⟨97280000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16318_16345 : f3_16318_16345.accept 3 ⟨⟨92160000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16318 done_p3_16333 (by decide +kernel)
theorem done_p3_16350 : p3_16350.accept 3 ⟨⟨92160000000,97280000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16371 : p3_16371.accept 3 ⟨⟨97280000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16350_16384 : f3_16350_16384.accept 3 ⟨⟨92160000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16350 done_p3_16371 (by decide +kernel)
theorem done_f3_16318_16384 : f3_16318_16384.accept 3 ⟨⟨92160000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16318_16345 done_f3_16350_16384 (by decide +kernel)
theorem done_f3_16267_16384 : f3_16267_16384.accept 3 ⟨⟨81920000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16267_16313 done_f3_16318_16384 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
