import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17451 : p3_17451.accept 3 ⟨⟨81920000000,87040000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17466 : p3_17466.accept 3 ⟨⟨81920000000,87040000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17451_17479 : f3_17451_17479.accept 3 ⟨⟨81920000000,87040000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17451 done_p3_17466 (by decide +kernel)
theorem done_p3_17485 : p3_17485.accept 3 ⟨⟨87040000000,89600000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17494 : p3_17494.accept 3 ⟨⟨89600000000,92160000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17485_17509 : f3_17485_17509.accept 3 ⟨⟨87040000000,92160000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17485 done_p3_17494 (by decide +kernel)
theorem done_p3_17513 : p3_17513.accept 3 ⟨⟨87040000000,92160000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17485_17524 : f3_17485_17524.accept 3 ⟨⟨87040000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17485_17509 done_p3_17513 (by decide +kernel)
theorem done_f3_17451_17524 : f3_17451_17524.accept 3 ⟨⟨81920000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17451_17479 done_f3_17485_17524 (by decide +kernel)
theorem done_p3_17531 : p3_17531.accept 3 ⟨⟨81920000000,84480000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17546 : p3_17546.accept 3 ⟨⟨84480000000,87040000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17531_17555 : f3_17531_17555.accept 3 ⟨⟨81920000000,87040000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17531 done_p3_17546 (by decide +kernel)
theorem done_p3_17560 : p3_17560.accept 3 ⟨⟨81920000000,87040000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17531_17578 : f3_17531_17578.accept 3 ⟨⟨81920000000,87040000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17531_17555 done_p3_17560 (by decide +kernel)
theorem done_p3_17582 : p3_17582.accept 3 ⟨⟨87040000000,92160000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17531_17601 : f3_17531_17601.accept 3 ⟨⟨81920000000,92160000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17531_17578 done_p3_17582 (by decide +kernel)
theorem done_f3_17451_17601 : f3_17451_17601.accept 3 ⟨⟨81920000000,92160000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17451_17524 done_f3_17531_17601 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
