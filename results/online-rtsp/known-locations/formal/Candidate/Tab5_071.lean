import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_8943 : p5_8943.accept 5 ⟨⟨20480000000,25600000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8958 : p5_8958.accept 5 ⟨⟨20480000000,25600000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8943_8969 : f5_8943_8969.accept 5 ⟨⟨20480000000,25600000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8943 done_p5_8958 (by decide +kernel)
theorem done_p5_8974 : p5_8974.accept 5 ⟨⟨25600000000,30720000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8989 : p5_8989.accept 5 ⟨⟨25600000000,30720000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8974_9000 : f5_8974_9000.accept 5 ⟨⟨25600000000,30720000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8974 done_p5_8989 (by decide +kernel)
theorem done_f5_8943_9000 : f5_8943_9000.accept 5 ⟨⟨20480000000,30720000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8943_8969 done_f5_8974_9000 (by decide +kernel)
theorem done_p5_9006 : p5_9006.accept 5 ⟨⟨20480000000,25600000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9021 : p5_9021.accept 5 ⟨⟨20480000000,25600000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9006_9032 : f5_9006_9032.accept 5 ⟨⟨20480000000,25600000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9006 done_p5_9021 (by decide +kernel)
theorem done_p5_9037 : p5_9037.accept 5 ⟨⟨25600000000,30720000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9052 : p5_9052.accept 5 ⟨⟨25600000000,30720000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9037_9063 : f5_9037_9063.accept 5 ⟨⟨25600000000,30720000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9037 done_p5_9052 (by decide +kernel)
theorem done_f5_9006_9063 : f5_9006_9063.accept 5 ⟨⟨20480000000,30720000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9006_9032 done_f5_9037_9063 (by decide +kernel)
theorem done_f5_8943_9063 : f5_8943_9063.accept 5 ⟨⟨20480000000,30720000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_8943_9000 done_f5_9006_9063 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
