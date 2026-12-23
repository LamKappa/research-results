import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_23409 : p4_23409.accept 4 ⟨⟨81920000000,87040000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23424 : p4_23424.accept 4 ⟨⟨81920000000,87040000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23409_23433 : f4_23409_23433.accept 4 ⟨⟨81920000000,87040000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23409 done_p4_23424 (by decide +kernel)
theorem done_p4_23438 : p4_23438.accept 4 ⟨⟨87040000000,92160000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23453 : p4_23453.accept 4 ⟨⟨87040000000,92160000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23438_23464 : f4_23438_23464.accept 4 ⟨⟨87040000000,92160000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23438 done_p4_23453 (by decide +kernel)
theorem done_f4_23409_23464 : f4_23409_23464.accept 4 ⟨⟨81920000000,92160000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23409_23433 done_f4_23438_23464 (by decide +kernel)
theorem done_p4_23469 : p4_23469.accept 4 ⟨⟨81920000000,87040000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23489 : p4_23489.accept 4 ⟨⟨87040000000,92160000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23504 : p4_23504.accept 4 ⟨⟨87040000000,92160000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23489_23515 : f4_23489_23515.accept 4 ⟨⟨87040000000,92160000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23489 done_p4_23504 (by decide +kernel)
theorem done_f4_23469_23515 : f4_23469_23515.accept 4 ⟨⟨81920000000,92160000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23469 done_f4_23489_23515 (by decide +kernel)
theorem done_f4_23409_23515 : f4_23409_23515.accept 4 ⟨⟨81920000000,92160000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23409_23464 done_f4_23469_23515 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
