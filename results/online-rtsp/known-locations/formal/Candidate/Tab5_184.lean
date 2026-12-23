import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_23390 : p5_23390.accept 5 ⟨⟨81920000000,87040000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23405 : p5_23405.accept 5 ⟨⟨81920000000,87040000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23390_23416 : f5_23390_23416.accept 5 ⟨⟨81920000000,87040000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23390 done_p5_23405 (by decide +kernel)
theorem done_p5_23421 : p5_23421.accept 5 ⟨⟨87040000000,92160000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23436 : p5_23436.accept 5 ⟨⟨87040000000,92160000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23421_23447 : f5_23421_23447.accept 5 ⟨⟨87040000000,92160000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23421 done_p5_23436 (by decide +kernel)
theorem done_f5_23390_23447 : f5_23390_23447.accept 5 ⟨⟨81920000000,92160000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23390_23416 done_f5_23421_23447 (by decide +kernel)
theorem done_p5_23453 : p5_23453.accept 5 ⟨⟨81920000000,87040000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23468 : p5_23468.accept 5 ⟨⟨81920000000,87040000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23453_23479 : f5_23453_23479.accept 5 ⟨⟨81920000000,87040000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23453 done_p5_23468 (by decide +kernel)
theorem done_p5_23484 : p5_23484.accept 5 ⟨⟨87040000000,92160000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23499 : p5_23499.accept 5 ⟨⟨87040000000,92160000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23484_23510 : f5_23484_23510.accept 5 ⟨⟨87040000000,92160000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23484 done_p5_23499 (by decide +kernel)
theorem done_f5_23453_23510 : f5_23453_23510.accept 5 ⟨⟨81920000000,92160000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23453_23479 done_f5_23484_23510 (by decide +kernel)
theorem done_f5_23390_23510 : f5_23390_23510.accept 5 ⟨⟨81920000000,92160000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_23390_23447 done_f5_23453_23510 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
