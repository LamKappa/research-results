import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_18560 : p3_18560.accept 3 ⟨⟨133120000000,135680000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18575 : p3_18575.accept 3 ⟨⟨135680000000,138240000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18560_18584 : f3_18560_18584.accept 3 ⟨⟨133120000000,138240000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18560 done_p3_18575 (by decide +kernel)
theorem done_p3_18589 : p3_18589.accept 3 ⟨⟨133120000000,135680000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18614 : p3_18614.accept 3 ⟨⟨135680000000,138240000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18589_18625 : f3_18589_18625.accept 3 ⟨⟨133120000000,138240000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18589 done_p3_18614 (by decide +kernel)
theorem done_f3_18560_18625 : f3_18560_18625.accept 3 ⟨⟨133120000000,138240000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18560_18584 done_f3_18589_18625 (by decide +kernel)
theorem done_p3_18630 : p3_18630.accept 3 ⟨⟨138240000000,143360000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18560_18650 : f3_18560_18650.accept 3 ⟨⟨133120000000,143360000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18560_18625 done_p3_18630 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
