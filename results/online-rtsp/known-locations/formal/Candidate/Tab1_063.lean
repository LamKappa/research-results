import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7616 : p1_7616.accept 1 ⟨⟨66560000000,71680000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7638 : p1_7638.accept 1 ⟨⟨66560000000,69120000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7656 : p1_7656.accept 1 ⟨⟨66560000000,69120000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7638_7667 : f1_7638_7667.accept 1 ⟨⟨66560000000,69120000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7638 done_p1_7656 (by decide +kernel)
theorem done_p1_7671 : p1_7671.accept 1 ⟨⟨69120000000,71680000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7638_7692 : f1_7638_7692.accept 1 ⟨⟨66560000000,71680000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7638_7667 done_p1_7671 (by decide +kernel)
theorem done_f1_7616_7692 : f1_7616_7692.accept 1 ⟨⟨66560000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7616 done_f1_7638_7692 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
