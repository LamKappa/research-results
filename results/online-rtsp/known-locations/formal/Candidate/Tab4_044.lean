import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_5641 : p4_5641.accept 4 ⟨⟨40960000000,46080000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5657 : p4_5657.accept 4 ⟨⟨40960000000,46080000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5641_5671 : f4_5641_5671.accept 4 ⟨⟨40960000000,46080000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5641 done_p4_5657 (by decide +kernel)
theorem done_p4_5677 : p4_5677.accept 4 ⟨⟨46080000000,51200000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5701 : p4_5701.accept 4 ⟨⟨46080000000,51200000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5677_5724 : f4_5677_5724.accept 4 ⟨⟨46080000000,51200000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5677 done_p4_5701 (by decide +kernel)
theorem done_f4_5641_5724 : f4_5641_5724.accept 4 ⟨⟨40960000000,51200000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5641_5671 done_f4_5677_5724 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
