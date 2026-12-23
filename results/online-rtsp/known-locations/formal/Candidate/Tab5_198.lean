import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24939 : p5_24939.accept 5 ⟨⟨81920000000,87040000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24964 : p5_24964.accept 5 ⟨⟨87040000000,92160000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24939_24980 : f5_24939_24980.accept 5 ⟨⟨81920000000,92160000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_24939 done_p5_24964 (by decide +kernel)
theorem done_p5_24985 : p5_24985.accept 5 ⟨⟨81920000000,92160000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24939_25003 : f5_24939_25003.accept 5 ⟨⟨81920000000,92160000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_24939_24980 done_p5_24985 (by decide +kernel)
theorem done_p5_25010 : p5_25010.accept 5 ⟨⟨92160000000,97280000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25026 : p5_25026.accept 5 ⟨⟨97280000000,102400000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25010_25035 : f5_25010_25035.accept 5 ⟨⟨92160000000,102400000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_25010 done_p5_25026 (by decide +kernel)
theorem done_p5_25039 : p5_25039.accept 5 ⟨⟨92160000000,102400000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25010_25050 : f5_25010_25050.accept 5 ⟨⟨92160000000,102400000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25010_25035 done_p5_25039 (by decide +kernel)
theorem done_f5_24939_25050 : f5_24939_25050.accept 5 ⟨⟨81920000000,102400000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24939_25003 done_f5_25010_25050 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
