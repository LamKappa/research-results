import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4310 : p5_4310.accept 5 ⟨⟨10240000000,15360000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4328 : p5_4328.accept 5 ⟨⟨15360000000,20480000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4310_4340 : f5_4310_4340.accept 5 ⟨⟨10240000000,20480000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_4310 done_p5_4328 (by decide +kernel)
theorem done_p5_4345 : p5_4345.accept 5 ⟨⟨10240000000,15360000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4360 : p5_4360.accept 5 ⟨⟨15360000000,20480000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4345_4371 : f5_4345_4371.accept 5 ⟨⟨10240000000,20480000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_4345 done_p5_4360 (by decide +kernel)
theorem done_f5_4310_4371 : f5_4310_4371.accept 5 ⟨⟨10240000000,20480000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4310_4340 done_f5_4345_4371 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
