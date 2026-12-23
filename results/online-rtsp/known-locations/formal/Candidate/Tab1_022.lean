import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_2760 : p1_2760.accept 1 ⟨⟨25600000000,30720000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2780 : p1_2780.accept 1 ⟨⟨25600000000,28160000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2791 : p1_2791.accept 1 ⟨⟨25600000000,28160000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2780_2813 : f1_2780_2813.accept 1 ⟨⟨25600000000,28160000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2780 done_p1_2791 (by decide +kernel)
theorem done_p1_2817 : p1_2817.accept 1 ⟨⟨28160000000,30720000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2780_2828 : f1_2780_2828.accept 1 ⟨⟨25600000000,30720000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2780_2813 done_p1_2817 (by decide +kernel)
theorem done_f1_2760_2828 : f1_2760_2828.accept 1 ⟨⟨25600000000,30720000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2760 done_f1_2780_2828 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
