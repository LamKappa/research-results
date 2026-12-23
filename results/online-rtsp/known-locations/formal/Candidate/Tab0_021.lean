import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_2594 : p0_2594.accept 0 ⟨⟨30720000000,35840000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2622 : p0_2622.accept 0 ⟨⟨30720000000,33280000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2648 : p0_2648.accept 0 ⟨⟨30720000000,33280000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2622_2659 : f0_2622_2659.accept 0 ⟨⟨30720000000,33280000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2622 done_p0_2648 (by decide +kernel)
theorem done_p0_2664 : p0_2664.accept 0 ⟨⟨33280000000,35840000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2679 : p0_2679.accept 0 ⟨⟨33280000000,35840000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2664_2702 : f0_2664_2702.accept 0 ⟨⟨33280000000,35840000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2664 done_p0_2679 (by decide +kernel)
theorem done_f0_2622_2702 : f0_2622_2702.accept 0 ⟨⟨30720000000,35840000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2622_2659 done_f0_2664_2702 (by decide +kernel)
theorem done_f0_2594_2702 : f0_2594_2702.accept 0 ⟨⟨30720000000,35840000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2594 done_f0_2622_2702 (by decide +kernel)
theorem done_p0_2706 : p0_2706.accept 0 ⟨⟨35840000000,40960000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2717 : p0_2717.accept 0 ⟨⟨35840000000,38400000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2723 : p0_2723.accept 0 ⟨⟨35840000000,38400000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2717_2744 : f0_2717_2744.accept 0 ⟨⟨35840000000,38400000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2717 done_p0_2723 (by decide +kernel)
theorem done_p0_2747 : p0_2747.accept 0 ⟨⟨38400000000,40960000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2717_2751 : f0_2717_2751.accept 0 ⟨⟨35840000000,40960000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2717_2744 done_p0_2747 (by decide +kernel)
theorem done_f0_2706_2751 : f0_2706_2751.accept 0 ⟨⟨35840000000,40960000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2706 done_f0_2717_2751 (by decide +kernel)
theorem done_f0_2594_2751 : f0_2594_2751.accept 0 ⟨⟨30720000000,40960000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2594_2702 done_f0_2706_2751 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
