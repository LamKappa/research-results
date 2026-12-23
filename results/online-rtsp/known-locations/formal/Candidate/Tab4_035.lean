import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4506 : p4_4506.accept 4 ⟨⟨66560000000,69120000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4528 : p4_4528.accept 4 ⟨⟨69120000000,71680000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4506_4531 : f4_4506_4531.accept 4 ⟨⟨66560000000,71680000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4506 done_p4_4528 (by decide +kernel)
theorem done_p4_4537 : p4_4537.accept 4 ⟨⟨66560000000,69120000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4558 : p4_4558.accept 4 ⟨⟨66560000000,67840000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4580 : p4_4580.accept 4 ⟨⟨67840000000,69120000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4558_4587 : f4_4558_4587.accept 4 ⟨⟨66560000000,69120000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4558 done_p4_4580 (by decide +kernel)
theorem done_f4_4537_4587 : f4_4537_4587.accept 4 ⟨⟨66560000000,69120000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4537 done_f4_4558_4587 (by decide +kernel)
theorem done_p4_4590 : p4_4590.accept 4 ⟨⟨69120000000,71680000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4537_4600 : f4_4537_4600.accept 4 ⟨⟨66560000000,71680000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4537_4587 done_p4_4590 (by decide +kernel)
theorem done_f4_4506_4600 : f4_4506_4600.accept 4 ⟨⟨66560000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4506_4531 done_f4_4537_4600 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
