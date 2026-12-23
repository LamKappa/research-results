import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7486 : p1_7486.accept 1 ⟨⟨61440000000,64000000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7512 : p1_7512.accept 1 ⟨⟨64000000000,66560000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7486_7528 : f1_7486_7528.accept 1 ⟨⟨61440000000,66560000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7486 done_p1_7512 (by decide +kernel)
theorem done_p1_7534 : p1_7534.accept 1 ⟨⟨61440000000,64000000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7550 : p1_7550.accept 1 ⟨⟨61440000000,64000000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7534_7572 : f1_7534_7572.accept 1 ⟨⟨61440000000,64000000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7534 done_p1_7550 (by decide +kernel)
theorem done_p1_7577 : p1_7577.accept 1 ⟨⟨64000000000,66560000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7594 : p1_7594.accept 1 ⟨⟨64000000000,66560000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7577_7611 : f1_7577_7611.accept 1 ⟨⟨64000000000,66560000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7577 done_p1_7594 (by decide +kernel)
theorem done_f1_7534_7611 : f1_7534_7611.accept 1 ⟨⟨61440000000,66560000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7534_7572 done_f1_7577_7611 (by decide +kernel)
theorem done_f1_7486_7611 : f1_7486_7611.accept 1 ⟨⟨61440000000,66560000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_7486_7528 done_f1_7534_7611 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
