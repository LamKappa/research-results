import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_12501 : p3_12501.accept 3 ⟨⟨61440000000,64000000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12520 : p3_12520.accept 3 ⟨⟨64000000000,66560000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12501_12537 : f3_12501_12537.accept 3 ⟨⟨61440000000,66560000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12501 done_p3_12520 (by decide +kernel)
theorem done_p3_12541 : p3_12541.accept 3 ⟨⟨61440000000,66560000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12501_12560 : f3_12501_12560.accept 3 ⟨⟨61440000000,66560000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12501_12537 done_p3_12541 (by decide +kernel)
theorem done_p3_12566 : p3_12566.accept 3 ⟨⟨66560000000,71680000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12593 : p3_12593.accept 3 ⟨⟨66560000000,71680000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12566_12613 : f3_12566_12613.accept 3 ⟨⟨66560000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12566 done_p3_12593 (by decide +kernel)
theorem done_f3_12501_12613 : f3_12501_12613.accept 3 ⟨⟨61440000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12501_12560 done_f3_12566_12613 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
