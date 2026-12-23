import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_15658 : p4_15658.accept 4 ⟨⟨122880000000,133120000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15687 : p4_15687.accept 4 ⟨⟨122880000000,128000000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15713 : p4_15713.accept 4 ⟨⟨128000000000,133120000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15687_15734 : f4_15687_15734.accept 4 ⟨⟨122880000000,133120000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15687 done_p4_15713 (by decide +kernel)
theorem done_f4_15658_15734 : f4_15658_15734.accept 4 ⟨⟨122880000000,133120000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15658 done_f4_15687_15734 (by decide +kernel)
theorem done_p4_15740 : p4_15740.accept 4 ⟨⟨133120000000,138240000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15757 : p4_15757.accept 4 ⟨⟨138240000000,143360000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15740_15766 : f4_15740_15766.accept 4 ⟨⟨133120000000,143360000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15740 done_p4_15757 (by decide +kernel)
theorem done_p4_15771 : p4_15771.accept 4 ⟨⟨133120000000,138240000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15790 : p4_15790.accept 4 ⟨⟨138240000000,143360000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15771_15801 : f4_15771_15801.accept 4 ⟨⟨133120000000,143360000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15771 done_p4_15790 (by decide +kernel)
theorem done_f4_15740_15801 : f4_15740_15801.accept 4 ⟨⟨133120000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_15740_15766 done_f4_15771_15801 (by decide +kernel)
theorem done_f4_15658_15801 : f4_15658_15801.accept 4 ⟨⟨122880000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15658_15734 done_f4_15740_15801 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
