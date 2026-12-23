import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7701 : p1_7701.accept 1 ⟨⟨61440000000,64000000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7727 : p1_7727.accept 1 ⟨⟨61440000000,64000000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7701_7738 : f1_7701_7738.accept 1 ⟨⟨61440000000,64000000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7701 done_p1_7727 (by decide +kernel)
theorem done_p1_7744 : p1_7744.accept 1 ⟨⟨64000000000,66560000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7770 : p1_7770.accept 1 ⟨⟨64000000000,66560000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7744_7785 : f1_7744_7785.accept 1 ⟨⟨64000000000,66560000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7744 done_p1_7770 (by decide +kernel)
theorem done_f1_7701_7785 : f1_7701_7785.accept 1 ⟨⟨61440000000,66560000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7701_7738 done_f1_7744_7785 (by decide +kernel)
theorem done_p1_7791 : p1_7791.accept 1 ⟨⟨61440000000,64000000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7806 : p1_7806.accept 1 ⟨⟨61440000000,64000000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7791_7817 : f1_7791_7817.accept 1 ⟨⟨61440000000,64000000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7791 done_p1_7806 (by decide +kernel)
theorem done_p1_7822 : p1_7822.accept 1 ⟨⟨64000000000,66560000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7837 : p1_7837.accept 1 ⟨⟨64000000000,66560000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7822_7850 : f1_7822_7850.accept 1 ⟨⟨64000000000,66560000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7822 done_p1_7837 (by decide +kernel)
theorem done_f1_7791_7850 : f1_7791_7850.accept 1 ⟨⟨61440000000,66560000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7791_7817 done_f1_7822_7850 (by decide +kernel)
theorem done_f1_7701_7850 : f1_7701_7850.accept 1 ⟨⟨61440000000,66560000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_7701_7785 done_f1_7791_7850 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
