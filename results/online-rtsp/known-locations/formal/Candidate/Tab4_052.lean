import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_6706 : p4_6706.accept 4 ⟨⟨71680000000,74240000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6732 : p4_6732.accept 4 ⟨⟨74240000000,76800000000⟩,⟨133120000000,135680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6747 : p4_6747.accept 4 ⟨⟨74240000000,76800000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6732_6760 : f4_6732_6760.accept 4 ⟨⟨74240000000,76800000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6732 done_p4_6747 (by decide +kernel)
theorem done_f4_6706_6760 : f4_6706_6760.accept 4 ⟨⟨71680000000,76800000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6706 done_f4_6732_6760 (by decide +kernel)
theorem done_p4_6766 : p4_6766.accept 4 ⟨⟨71680000000,74240000000⟩,⟨138240000000,140800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6781 : p4_6781.accept 4 ⟨⟨71680000000,74240000000⟩,⟨140800000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6766_6790 : f4_6766_6790.accept 4 ⟨⟨71680000000,74240000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6766 done_p4_6781 (by decide +kernel)
theorem done_p4_6795 : p4_6795.accept 4 ⟨⟨74240000000,76800000000⟩,⟨138240000000,140800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6810 : p4_6810.accept 4 ⟨⟨74240000000,76800000000⟩,⟨140800000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6795_6821 : f4_6795_6821.accept 4 ⟨⟨74240000000,76800000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6795 done_p4_6810 (by decide +kernel)
theorem done_f4_6766_6821 : f4_6766_6821.accept 4 ⟨⟨71680000000,76800000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6766_6790 done_f4_6795_6821 (by decide +kernel)
theorem done_f4_6706_6821 : f4_6706_6821.accept 4 ⟨⟨71680000000,76800000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6706_6760 done_f4_6766_6821 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
