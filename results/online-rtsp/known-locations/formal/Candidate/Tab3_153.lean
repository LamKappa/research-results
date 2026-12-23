import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_19476 : p3_19476.accept 3 ⟨⟨81920000000,87040000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19491 : p3_19491.accept 3 ⟨⟨81920000000,87040000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19476_19502 : f3_19476_19502.accept 3 ⟨⟨81920000000,87040000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19476 done_p3_19491 (by decide +kernel)
theorem done_p3_19505 : p3_19505.accept 3 ⟨⟨87040000000,92160000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19476_19509 : f3_19476_19509.accept 3 ⟨⟨81920000000,92160000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19476_19502 done_p3_19505 (by decide +kernel)
theorem done_p3_19515 : p3_19515.accept 3 ⟨⟨81920000000,87040000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19540 : p3_19540.accept 3 ⟨⟨87040000000,92160000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19515_19560 : f3_19515_19560.accept 3 ⟨⟨81920000000,92160000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19515 done_p3_19540 (by decide +kernel)
theorem done_f3_19476_19560 : f3_19476_19560.accept 3 ⟨⟨81920000000,92160000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19476_19509 done_f3_19515_19560 (by decide +kernel)
theorem done_p3_19565 : p3_19565.accept 3 ⟨⟨92160000000,102400000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19584 : p3_19584.accept 3 ⟨⟨92160000000,102400000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19565_19595 : f3_19565_19595.accept 3 ⟨⟨92160000000,102400000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19565 done_p3_19584 (by decide +kernel)
theorem done_f3_19476_19595 : f3_19476_19595.accept 3 ⟨⟨81920000000,102400000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19476_19560 done_f3_19565_19595 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
