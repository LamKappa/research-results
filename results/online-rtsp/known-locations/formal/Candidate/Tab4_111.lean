import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14454 : p4_14454.accept 4 ⟨⟨81920000000,84480000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14467 : p4_14467.accept 4 ⟨⟨81920000000,84480000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14454_14480 : f4_14454_14480.accept 4 ⟨⟨81920000000,84480000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14454 done_p4_14467 (by decide +kernel)
theorem done_p4_14484 : p4_14484.accept 4 ⟨⟨84480000000,85760000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14490 : p4_14490.accept 4 ⟨⟨85760000000,87040000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14484_14510 : f4_14484_14510.accept 4 ⟨⟨84480000000,87040000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14484 done_p4_14490 (by decide +kernel)
theorem done_p4_14514 : p4_14514.accept 4 ⟨⟨84480000000,87040000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14484_14537 : f4_14484_14537.accept 4 ⟨⟨84480000000,87040000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14484_14510 done_p4_14514 (by decide +kernel)
theorem done_f4_14454_14537 : f4_14454_14537.accept 4 ⟨⟨81920000000,87040000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14454_14480 done_f4_14484_14537 (by decide +kernel)
theorem done_p4_14544 : p4_14544.accept 4 ⟨⟨81920000000,83200000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14556 : p4_14556.accept 4 ⟨⟨83200000000,84480000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14544_14568 : f4_14544_14568.accept 4 ⟨⟨81920000000,84480000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14544 done_p4_14556 (by decide +kernel)
theorem done_p4_14572 : p4_14572.accept 4 ⟨⟨81920000000,84480000000⟩,⟨161280000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14544_14589 : f4_14544_14589.accept 4 ⟨⟨81920000000,84480000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14544_14568 done_p4_14572 (by decide +kernel)
theorem done_p4_14593 : p4_14593.accept 4 ⟨⟨84480000000,87040000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14544_14606 : f4_14544_14606.accept 4 ⟨⟨81920000000,87040000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14544_14589 done_p4_14593 (by decide +kernel)
theorem done_f4_14454_14606 : f4_14454_14606.accept 4 ⟨⟨81920000000,87040000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14454_14537 done_f4_14544_14606 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
