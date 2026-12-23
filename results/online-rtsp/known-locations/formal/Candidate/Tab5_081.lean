import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_10216 : p5_10216.accept 5 ⟨⟨20480000000,25600000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10234 : p5_10234.accept 5 ⟨⟨25600000000,30720000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10216_10254 : f5_10216_10254.accept 5 ⟨⟨20480000000,30720000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_10216 done_p5_10234 (by decide +kernel)
theorem done_p5_10259 : p5_10259.accept 5 ⟨⟨20480000000,25600000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10274 : p5_10274.accept 5 ⟨⟨25600000000,30720000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10259_10285 : f5_10259_10285.accept 5 ⟨⟨20480000000,30720000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_10259 done_p5_10274 (by decide +kernel)
theorem done_f5_10216_10285 : f5_10216_10285.accept 5 ⟨⟨20480000000,30720000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_10216_10254 done_f5_10259_10285 (by decide +kernel)
theorem done_p5_10292 : p5_10292.accept 5 ⟨⟨30720000000,35840000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10307 : p5_10307.accept 5 ⟨⟨30720000000,35840000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10292_10316 : f5_10292_10316.accept 5 ⟨⟨30720000000,35840000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10292 done_p5_10307 (by decide +kernel)
theorem done_p5_10321 : p5_10321.accept 5 ⟨⟨35840000000,40960000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10292_10343 : f5_10292_10343.accept 5 ⟨⟨30720000000,40960000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10292_10316 done_p5_10321 (by decide +kernel)
theorem done_p5_10348 : p5_10348.accept 5 ⟨⟨30720000000,35840000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10363 : p5_10363.accept 5 ⟨⟨35840000000,40960000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10348_10372 : f5_10348_10372.accept 5 ⟨⟨30720000000,40960000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_10348 done_p5_10363 (by decide +kernel)
theorem done_f5_10292_10372 : f5_10292_10372.accept 5 ⟨⟨30720000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_10292_10343 done_f5_10348_10372 (by decide +kernel)
theorem done_f5_10216_10372 : f5_10216_10372.accept 5 ⟨⟨20480000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10216_10285 done_f5_10292_10372 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
