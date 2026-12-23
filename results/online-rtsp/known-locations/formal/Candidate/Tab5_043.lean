import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_5346 : p5_5346.accept 5 ⟨⟨30720000000,35840000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5368 : p5_5368.accept 5 ⟨⟨30720000000,33280000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5391 : p5_5391.accept 5 ⟨⟨33280000000,35840000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5368_5400 : f5_5368_5400.accept 5 ⟨⟨30720000000,35840000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_5368 done_p5_5391 (by decide +kernel)
theorem done_f5_5346_5400 : f5_5346_5400.accept 5 ⟨⟨30720000000,35840000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5346 done_f5_5368_5400 (by decide +kernel)
theorem done_p5_5405 : p5_5405.accept 5 ⟨⟨35840000000,40960000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5424 : p5_5424.accept 5 ⟨⟨35840000000,40960000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5405_5437 : f5_5405_5437.accept 5 ⟨⟨35840000000,40960000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5405 done_p5_5424 (by decide +kernel)
theorem done_f5_5346_5437 : f5_5346_5437.accept 5 ⟨⟨30720000000,40960000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5346_5400 done_f5_5405_5437 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
