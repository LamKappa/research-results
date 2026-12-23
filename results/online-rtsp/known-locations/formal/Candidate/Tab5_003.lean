import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_387 : p5_387.accept 5 ⟨⟨5120000000,10240000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_402 : p5_402.accept 5 ⟨⟨5120000000,10240000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_387_413 : f5_387_413.accept 5 ⟨⟨5120000000,10240000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_387 done_p5_402 (by decide +kernel)
theorem done_p5_418 : p5_418.accept 5 ⟨⟨5120000000,10240000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_433 : p5_433.accept 5 ⟨⟨5120000000,10240000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_418_444 : f5_418_444.accept 5 ⟨⟨5120000000,10240000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_418 done_p5_433 (by decide +kernel)
theorem done_f5_387_444 : f5_387_444.accept 5 ⟨⟨5120000000,10240000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_387_413 done_f5_418_444 (by decide +kernel)
theorem done_p5_450 : p5_450.accept 5 ⟨⟨5120000000,10240000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_465 : p5_465.accept 5 ⟨⟨5120000000,10240000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_450_476 : f5_450_476.accept 5 ⟨⟨5120000000,10240000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_450 done_p5_465 (by decide +kernel)
theorem done_p5_481 : p5_481.accept 5 ⟨⟨5120000000,10240000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_496 : p5_496.accept 5 ⟨⟨5120000000,10240000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_481_507 : f5_481_507.accept 5 ⟨⟨5120000000,10240000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_481 done_p5_496 (by decide +kernel)
theorem done_f5_450_507 : f5_450_507.accept 5 ⟨⟨5120000000,10240000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_450_476 done_f5_481_507 (by decide +kernel)
theorem done_f5_387_507 : f5_387_507.accept 5 ⟨⟨5120000000,10240000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_387_444 done_f5_450_507 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
