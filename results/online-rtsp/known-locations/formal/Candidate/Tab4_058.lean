import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_7561 : p4_7561.accept 4 ⟨⟨71680000000,74240000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7588 : p4_7588.accept 4 ⟨⟨71680000000,74240000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7561_7590 : f4_7561_7590.accept 4 ⟨⟨71680000000,74240000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7561 done_p4_7588 (by decide +kernel)
theorem done_p4_7595 : p4_7595.accept 4 ⟨⟨74240000000,76800000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7614 : p4_7614.accept 4 ⟨⟨74240000000,75520000000⟩,⟨156160000000,157440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7627 : p4_7627.accept 4 ⟨⟨74240000000,75520000000⟩,⟨157440000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7614_7638 : f4_7614_7638.accept 4 ⟨⟨74240000000,75520000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7614 done_p4_7627 (by decide +kernel)
theorem done_p4_7641 : p4_7641.accept 4 ⟨⟨75520000000,76800000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7614_7649 : f4_7614_7649.accept 4 ⟨⟨74240000000,76800000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7614_7638 done_p4_7641 (by decide +kernel)
theorem done_f4_7595_7649 : f4_7595_7649.accept 4 ⟨⟨74240000000,76800000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7595 done_f4_7614_7649 (by decide +kernel)
theorem done_f4_7561_7649 : f4_7561_7649.accept 4 ⟨⟨71680000000,76800000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7561_7590 done_f4_7595_7649 (by decide +kernel)
theorem done_p4_7654 : p4_7654.accept 4 ⟨⟨71680000000,74240000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7669 : p4_7669.accept 4 ⟨⟨74240000000,75520000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7675 : p4_7675.accept 4 ⟨⟨75520000000,76800000000⟩,⟨158720000000,160000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7688 : p4_7688.accept 4 ⟨⟨75520000000,76800000000⟩,⟨160000000000,161280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7675_7699 : f4_7675_7699.accept 4 ⟨⟨75520000000,76800000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7675 done_p4_7688 (by decide +kernel)
theorem done_f4_7669_7699 : f4_7669_7699.accept 4 ⟨⟨74240000000,76800000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7669 done_f4_7675_7699 (by decide +kernel)
theorem done_p4_7702 : p4_7702.accept 4 ⟨⟨74240000000,76800000000⟩,⟨161280000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7669_7716 : f4_7669_7716.accept 4 ⟨⟨74240000000,76800000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7669_7699 done_p4_7702 (by decide +kernel)
theorem done_f4_7654_7716 : f4_7654_7716.accept 4 ⟨⟨71680000000,76800000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7654 done_f4_7669_7716 (by decide +kernel)
theorem done_f4_7561_7716 : f4_7561_7716.accept 4 ⟨⟨71680000000,76800000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7561_7649 done_f4_7654_7716 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
