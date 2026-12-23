import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_2610 : p1_2610.accept 1 ⟨⟨20480000000,23040000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2635 : p1_2635.accept 1 ⟨⟨23040000000,25600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2610_2648 : f1_2610_2648.accept 1 ⟨⟨20480000000,25600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_2610 done_p1_2635 (by decide +kernel)
theorem done_p1_2654 : p1_2654.accept 1 ⟨⟨20480000000,23040000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2675 : p1_2675.accept 1 ⟨⟨20480000000,23040000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2654_2692 : f1_2654_2692.accept 1 ⟨⟨20480000000,23040000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2654 done_p1_2675 (by decide +kernel)
theorem done_p1_2697 : p1_2697.accept 1 ⟨⟨23040000000,25600000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2719 : p1_2719.accept 1 ⟨⟨23040000000,24320000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2740 : p1_2740.accept 1 ⟨⟨24320000000,25600000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2719_2755 : f1_2719_2755.accept 1 ⟨⟨23040000000,25600000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_2719 done_p1_2740 (by decide +kernel)
theorem done_f1_2697_2755 : f1_2697_2755.accept 1 ⟨⟨23040000000,25600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2697 done_f1_2719_2755 (by decide +kernel)
theorem done_f1_2654_2755 : f1_2654_2755.accept 1 ⟨⟨20480000000,25600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2654_2692 done_f1_2697_2755 (by decide +kernel)
theorem done_f1_2610_2755 : f1_2610_2755.accept 1 ⟨⟨20480000000,25600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2610_2648 done_f1_2654_2755 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
