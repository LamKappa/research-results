import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_6291 : p4_6291.accept 4 ⟨⟨61440000000,64000000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6306 : p4_6306.accept 4 ⟨⟨64000000000,66560000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6291_6317 : f4_6291_6317.accept 4 ⟨⟨61440000000,66560000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6291 done_p4_6306 (by decide +kernel)
theorem done_p4_6322 : p4_6322.accept 4 ⟨⟨61440000000,64000000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6337 : p4_6337.accept 4 ⟨⟨64000000000,66560000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6322_6348 : f4_6322_6348.accept 4 ⟨⟨61440000000,66560000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6322 done_p4_6337 (by decide +kernel)
theorem done_f4_6291_6348 : f4_6291_6348.accept 4 ⟨⟨61440000000,66560000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6291_6317 done_f4_6322_6348 (by decide +kernel)
theorem done_p4_6354 : p4_6354.accept 4 ⟨⟨66560000000,69120000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6373 : p4_6373.accept 4 ⟨⟨69120000000,71680000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6354_6392 : f4_6354_6392.accept 4 ⟨⟨66560000000,71680000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6354 done_p4_6373 (by decide +kernel)
theorem done_p4_6397 : p4_6397.accept 4 ⟨⟨66560000000,69120000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6412 : p4_6412.accept 4 ⟨⟨69120000000,71680000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6397_6427 : f4_6397_6427.accept 4 ⟨⟨66560000000,71680000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6397 done_p4_6412 (by decide +kernel)
theorem done_f4_6354_6427 : f4_6354_6427.accept 4 ⟨⟨66560000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6354_6392 done_f4_6397_6427 (by decide +kernel)
theorem done_f4_6291_6427 : f4_6291_6427.accept 4 ⟨⟨61440000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6291_6348 done_f4_6354_6427 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
