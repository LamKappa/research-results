import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_20547 : p5_20547.accept 5 ⟨⟨81920000000,87040000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20562 : p5_20562.accept 5 ⟨⟨81920000000,87040000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20547_20583 : f5_20547_20583.accept 5 ⟨⟨81920000000,87040000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20547 done_p5_20562 (by decide +kernel)
theorem done_p5_20588 : p5_20588.accept 5 ⟨⟨87040000000,92160000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20612 : p5_20612.accept 5 ⟨⟨87040000000,92160000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20588_20632 : f5_20588_20632.accept 5 ⟨⟨87040000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20588 done_p5_20612 (by decide +kernel)
theorem done_f5_20547_20632 : f5_20547_20632.accept 5 ⟨⟨81920000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20547_20583 done_f5_20588_20632 (by decide +kernel)
theorem done_p5_20639 : p5_20639.accept 5 ⟨⟨81920000000,84480000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20661 : p5_20661.accept 5 ⟨⟨84480000000,87040000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20639_20671 : f5_20639_20671.accept 5 ⟨⟨81920000000,87040000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_20639 done_p5_20661 (by decide +kernel)
theorem done_p5_20676 : p5_20676.accept 5 ⟨⟨81920000000,87040000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20639_20690 : f5_20639_20690.accept 5 ⟨⟨81920000000,87040000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20639_20671 done_p5_20676 (by decide +kernel)
theorem done_p5_20696 : p5_20696.accept 5 ⟨⟨87040000000,92160000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20712 : p5_20712.accept 5 ⟨⟨87040000000,92160000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20696_20723 : f5_20696_20723.accept 5 ⟨⟨87040000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20696 done_p5_20712 (by decide +kernel)
theorem done_f5_20639_20723 : f5_20639_20723.accept 5 ⟨⟨81920000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20639_20690 done_f5_20696_20723 (by decide +kernel)
theorem done_f5_20547_20723 : f5_20547_20723.accept 5 ⟨⟨81920000000,92160000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20547_20632 done_f5_20639_20723 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
