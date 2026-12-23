import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_20410 : p4_20410.accept 4 ⟨⟨112640000000,117760000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20425 : p4_20425.accept 4 ⟨⟨112640000000,117760000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20410_20436 : f4_20410_20436.accept 4 ⟨⟨112640000000,117760000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20410 done_p4_20425 (by decide +kernel)
theorem done_p4_20441 : p4_20441.accept 4 ⟨⟨117760000000,120320000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20454 : p4_20454.accept 4 ⟨⟨120320000000,121600000000⟩,⟨204800000000,207360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20475 : p4_20475.accept 4 ⟨⟨121600000000,122880000000⟩,⟨204800000000,206080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20490 : p4_20490.accept 4 ⟨⟨121600000000,122880000000⟩,⟨206080000000,207360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20475_20501 : f4_20475_20501.accept 4 ⟨⟨121600000000,122880000000⟩,⟨204800000000,207360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20475 done_p4_20490 (by decide +kernel)
theorem done_f4_20454_20501 : f4_20454_20501.accept 4 ⟨⟨120320000000,122880000000⟩,⟨204800000000,207360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20454 done_f4_20475_20501 (by decide +kernel)
theorem done_p4_20503 : p4_20503.accept 4 ⟨⟨120320000000,122880000000⟩,⟨207360000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20454_20506 : f4_20454_20506.accept 4 ⟨⟨120320000000,122880000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20454_20501 done_p4_20503 (by decide +kernel)
theorem done_f4_20441_20506 : f4_20441_20506.accept 4 ⟨⟨117760000000,122880000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20441 done_f4_20454_20506 (by decide +kernel)
theorem done_p4_20510 : p4_20510.accept 4 ⟨⟨117760000000,122880000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20441_20523 : f4_20441_20523.accept 4 ⟨⟨117760000000,122880000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20441_20506 done_p4_20510 (by decide +kernel)
theorem done_f4_20410_20523 : f4_20410_20523.accept 4 ⟨⟨112640000000,122880000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20410_20436 done_f4_20441_20523 (by decide +kernel)
theorem done_p4_20529 : p4_20529.accept 4 ⟨⟨112640000000,117760000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20545 : p4_20545.accept 4 ⟨⟨112640000000,117760000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20529_20559 : f4_20529_20559.accept 4 ⟨⟨112640000000,117760000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20529 done_p4_20545 (by decide +kernel)
theorem done_p4_20563 : p4_20563.accept 4 ⟨⟨117760000000,122880000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20529_20584 : f4_20529_20584.accept 4 ⟨⟨112640000000,122880000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20529_20559 done_p4_20563 (by decide +kernel)
theorem done_f4_20410_20584 : f4_20410_20584.accept 4 ⟨⟨112640000000,122880000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20410_20523 done_f4_20529_20584 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
