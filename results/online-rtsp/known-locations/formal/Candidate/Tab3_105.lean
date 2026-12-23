import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_13541 : p3_13541.accept 3 ⟨⟨71680000000,76800000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13568 : p3_13568.accept 3 ⟨⟨76800000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13541_13590 : f3_13541_13590.accept 3 ⟨⟨71680000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13541 done_p3_13568 (by decide +kernel)
theorem done_p3_13596 : p3_13596.accept 3 ⟨⟨71680000000,76800000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13615 : p3_13615.accept 3 ⟨⟨71680000000,76800000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13596_13632 : f3_13596_13632.accept 3 ⟨⟨71680000000,76800000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13596 done_p3_13615 (by decide +kernel)
theorem done_p3_13636 : p3_13636.accept 3 ⟨⟨76800000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13596_13645 : f3_13596_13645.accept 3 ⟨⟨71680000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13596_13632 done_p3_13636 (by decide +kernel)
theorem done_f3_13541_13645 : f3_13541_13645.accept 3 ⟨⟨71680000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13541_13590 done_f3_13596_13645 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
