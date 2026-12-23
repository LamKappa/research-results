import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_11313 : p1_11313.accept 1 ⟨⟨133120000000,134400000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11335 : p1_11335.accept 1 ⟨⟨134400000000,135680000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11313_11344 : f1_11313_11344.accept 1 ⟨⟨133120000000,135680000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11313 done_p1_11335 (by decide +kernel)
theorem done_p1_11349 : p1_11349.accept 1 ⟨⟨133120000000,135680000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11313_11357 : f1_11313_11357.accept 1 ⟨⟨133120000000,135680000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11313_11344 done_p1_11349 (by decide +kernel)
theorem done_p1_11360 : p1_11360.accept 1 ⟨⟨135680000000,138240000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11313_11364 : f1_11313_11364.accept 1 ⟨⟨133120000000,138240000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11313_11357 done_p1_11360 (by decide +kernel)
theorem done_p1_11369 : p1_11369.accept 1 ⟨⟨133120000000,138240000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11313_11385 : f1_11313_11385.accept 1 ⟨⟨133120000000,138240000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11313_11364 done_p1_11369 (by decide +kernel)
theorem done_p1_11389 : p1_11389.accept 1 ⟨⟨138240000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11313_11400 : f1_11313_11400.accept 1 ⟨⟨133120000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11313_11385 done_p1_11389 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
