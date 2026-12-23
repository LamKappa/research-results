import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5630 : p0_5630.accept 0 ⟨⟨40960000000,43520000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5651 : p0_5651.accept 0 ⟨⟨43520000000,46080000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5672 : p0_5672.accept 0 ⟨⟨43520000000,46080000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5651_5681 : f0_5651_5681.accept 0 ⟨⟨43520000000,46080000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5651 done_p0_5672 (by decide +kernel)
theorem done_f0_5630_5681 : f0_5630_5681.accept 0 ⟨⟨40960000000,46080000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5630 done_f0_5651_5681 (by decide +kernel)
theorem done_p0_5685 : p0_5685.accept 0 ⟨⟨40960000000,46080000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5630_5702 : f0_5630_5702.accept 0 ⟨⟨40960000000,46080000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5630_5681 done_p0_5685 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
