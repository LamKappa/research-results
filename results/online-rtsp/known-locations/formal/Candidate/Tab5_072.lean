import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_9070 : p5_9070.accept 5 ⟨⟨30720000000,35840000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9085 : p5_9085.accept 5 ⟨⟨30720000000,35840000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9070_9096 : f5_9070_9096.accept 5 ⟨⟨30720000000,35840000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9070 done_p5_9085 (by decide +kernel)
theorem done_p5_9101 : p5_9101.accept 5 ⟨⟨35840000000,40960000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9116 : p5_9116.accept 5 ⟨⟨35840000000,40960000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9101_9127 : f5_9101_9127.accept 5 ⟨⟨35840000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9101 done_p5_9116 (by decide +kernel)
theorem done_f5_9070_9127 : f5_9070_9127.accept 5 ⟨⟨30720000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9070_9096 done_f5_9101_9127 (by decide +kernel)
theorem done_p5_9133 : p5_9133.accept 5 ⟨⟨30720000000,35840000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9148 : p5_9148.accept 5 ⟨⟨30720000000,35840000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9133_9159 : f5_9133_9159.accept 5 ⟨⟨30720000000,35840000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9133 done_p5_9148 (by decide +kernel)
theorem done_p5_9164 : p5_9164.accept 5 ⟨⟨35840000000,40960000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9179 : p5_9179.accept 5 ⟨⟨35840000000,40960000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9164_9190 : f5_9164_9190.accept 5 ⟨⟨35840000000,40960000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9164 done_p5_9179 (by decide +kernel)
theorem done_f5_9133_9190 : f5_9133_9190.accept 5 ⟨⟨30720000000,40960000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9133_9159 done_f5_9164_9190 (by decide +kernel)
theorem done_f5_9070_9190 : f5_9070_9190.accept 5 ⟨⟨30720000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_9070_9127 done_f5_9133_9190 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
