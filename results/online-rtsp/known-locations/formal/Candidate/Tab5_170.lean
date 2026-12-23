import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_21601 : p5_21601.accept 5 ⟨⟨81920000000,87040000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21616 : p5_21616.accept 5 ⟨⟨81920000000,87040000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21601_21625 : f5_21601_21625.accept 5 ⟨⟨81920000000,87040000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21601 done_p5_21616 (by decide +kernel)
theorem done_p5_21630 : p5_21630.accept 5 ⟨⟨87040000000,92160000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21643 : p5_21643.accept 5 ⟨⟨87040000000,92160000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21630_21654 : f5_21630_21654.accept 5 ⟨⟨87040000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21630 done_p5_21643 (by decide +kernel)
theorem done_f5_21601_21654 : f5_21601_21654.accept 5 ⟨⟨81920000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21601_21625 done_f5_21630_21654 (by decide +kernel)
theorem done_p5_21660 : p5_21660.accept 5 ⟨⟨81920000000,87040000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21687 : p5_21687.accept 5 ⟨⟨87040000000,92160000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21702 : p5_21702.accept 5 ⟨⟨87040000000,92160000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21687_21713 : f5_21687_21713.accept 5 ⟨⟨87040000000,92160000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21687 done_p5_21702 (by decide +kernel)
theorem done_f5_21660_21713 : f5_21660_21713.accept 5 ⟨⟨81920000000,92160000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_21660 done_f5_21687_21713 (by decide +kernel)
theorem done_f5_21601_21713 : f5_21601_21713.accept 5 ⟨⟨81920000000,92160000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_21601_21654 done_f5_21660_21713 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
