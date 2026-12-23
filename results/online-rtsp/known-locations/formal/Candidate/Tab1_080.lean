import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9732 : p1_9732.accept 1 ⟨⟨40960000000,51200000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9757 : p1_9757.accept 1 ⟨⟨40960000000,51200000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9732_9775 : f1_9732_9775.accept 1 ⟨⟨40960000000,51200000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9732 done_p1_9757 (by decide +kernel)
theorem done_p1_9780 : p1_9780.accept 1 ⟨⟨51200000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9796 : p1_9796.accept 1 ⟨⟨51200000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9780_9818 : f1_9780_9818.accept 1 ⟨⟨51200000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9780 done_p1_9796 (by decide +kernel)
theorem done_f1_9732_9818 : f1_9732_9818.accept 1 ⟨⟨40960000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9732_9775 done_f1_9780_9818 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
