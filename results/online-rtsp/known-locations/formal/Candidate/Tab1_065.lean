import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7857 : p1_7857.accept 1 ⟨⟨66560000000,69120000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7872 : p1_7872.accept 1 ⟨⟨66560000000,69120000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7857_7883 : f1_7857_7883.accept 1 ⟨⟨66560000000,69120000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7857 done_p1_7872 (by decide +kernel)
theorem done_p1_7887 : p1_7887.accept 1 ⟨⟨69120000000,71680000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7857_7908 : f1_7857_7908.accept 1 ⟨⟨66560000000,71680000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7857_7883 done_p1_7887 (by decide +kernel)
theorem done_p1_7914 : p1_7914.accept 1 ⟨⟨66560000000,69120000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7929 : p1_7929.accept 1 ⟨⟨66560000000,69120000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7914_7950 : f1_7914_7950.accept 1 ⟨⟨66560000000,69120000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7914 done_p1_7929 (by decide +kernel)
theorem done_p1_7955 : p1_7955.accept 1 ⟨⟨69120000000,71680000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7971 : p1_7971.accept 1 ⟨⟨69120000000,70400000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7986 : p1_7986.accept 1 ⟨⟨70400000000,71680000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7971_7997 : f1_7971_7997.accept 1 ⟨⟨69120000000,71680000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7971 done_p1_7986 (by decide +kernel)
theorem done_f1_7955_7997 : f1_7955_7997.accept 1 ⟨⟨69120000000,71680000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7955 done_f1_7971_7997 (by decide +kernel)
theorem done_f1_7914_7997 : f1_7914_7997.accept 1 ⟨⟨66560000000,71680000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7914_7950 done_f1_7955_7997 (by decide +kernel)
theorem done_f1_7857_7997 : f1_7857_7997.accept 1 ⟨⟨66560000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_7857_7908 done_f1_7914_7997 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
