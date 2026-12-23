import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_8003 : p1_8003.accept 1 ⟨⟨71680000000,76800000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8016 : p1_8016.accept 1 ⟨⟨71680000000,74240000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8032 : p1_8032.accept 1 ⟨⟨74240000000,76800000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8016_8040 : f1_8016_8040.accept 1 ⟨⟨71680000000,76800000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8016 done_p1_8032 (by decide +kernel)
theorem done_f1_8003_8040 : f1_8003_8040.accept 1 ⟨⟨71680000000,76800000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8003 done_f1_8016_8040 (by decide +kernel)
theorem done_p1_8044 : p1_8044.accept 1 ⟨⟨76800000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8003_8059 : f1_8003_8059.accept 1 ⟨⟨71680000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8003_8040 done_p1_8044 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
