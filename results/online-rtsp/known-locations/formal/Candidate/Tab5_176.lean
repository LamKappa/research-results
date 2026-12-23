import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_22270 : p5_22270.accept 5 ⟨⟨81920000000,87040000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22284 : p5_22284.accept 5 ⟨⟨81920000000,87040000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22270_22295 : f5_22270_22295.accept 5 ⟨⟨81920000000,87040000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22270 done_p5_22284 (by decide +kernel)
theorem done_p5_22300 : p5_22300.accept 5 ⟨⟨87040000000,92160000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22315 : p5_22315.accept 5 ⟨⟨87040000000,92160000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22300_22326 : f5_22300_22326.accept 5 ⟨⟨87040000000,92160000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22300 done_p5_22315 (by decide +kernel)
theorem done_f5_22270_22326 : f5_22270_22326.accept 5 ⟨⟨81920000000,92160000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22270_22295 done_f5_22300_22326 (by decide +kernel)
theorem done_p5_22332 : p5_22332.accept 5 ⟨⟨81920000000,87040000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22347 : p5_22347.accept 5 ⟨⟨81920000000,87040000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22332_22358 : f5_22332_22358.accept 5 ⟨⟨81920000000,87040000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22332 done_p5_22347 (by decide +kernel)
theorem done_p5_22363 : p5_22363.accept 5 ⟨⟨87040000000,92160000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22378 : p5_22378.accept 5 ⟨⟨87040000000,92160000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22363_22389 : f5_22363_22389.accept 5 ⟨⟨87040000000,92160000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22363 done_p5_22378 (by decide +kernel)
theorem done_f5_22332_22389 : f5_22332_22389.accept 5 ⟨⟨81920000000,92160000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22332_22358 done_f5_22363_22389 (by decide +kernel)
theorem done_f5_22270_22389 : f5_22270_22389.accept 5 ⟨⟨81920000000,92160000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_22270_22326 done_f5_22332_22389 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
