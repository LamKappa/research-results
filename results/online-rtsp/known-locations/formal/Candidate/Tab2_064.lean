import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_7325 : p2_7325.accept 2 ⟨⟨81920000000,87040000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7340 : p2_7340.accept 2 ⟨⟨81920000000,87040000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7325_7351 : f2_7325_7351.accept 2 ⟨⟨81920000000,87040000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7325 done_p2_7340 (by decide +kernel)
theorem done_p2_7356 : p2_7356.accept 2 ⟨⟨87040000000,92160000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7377 : p2_7377.accept 2 ⟨⟨87040000000,92160000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7356_7400 : f2_7356_7400.accept 2 ⟨⟨87040000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7356 done_p2_7377 (by decide +kernel)
theorem done_f2_7325_7400 : f2_7325_7400.accept 2 ⟨⟨81920000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7325_7351 done_f2_7356_7400 (by decide +kernel)
theorem done_p2_7405 : p2_7405.accept 2 ⟨⟨81920000000,87040000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7427 : p2_7427.accept 2 ⟨⟨87040000000,92160000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7405_7433 : f2_7405_7433.accept 2 ⟨⟨81920000000,92160000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_7405 done_p2_7427 (by decide +kernel)
theorem done_f2_7325_7433 : f2_7325_7433.accept 2 ⟨⟨81920000000,92160000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7325_7400 done_f2_7405_7433 (by decide +kernel)
theorem done_p2_7439 : p2_7439.accept 2 ⟨⟨92160000000,97280000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7458 : p2_7458.accept 2 ⟨⟨97280000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7439_7467 : f2_7439_7467.accept 2 ⟨⟨92160000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_7439 done_p2_7458 (by decide +kernel)
theorem done_p2_7473 : p2_7473.accept 2 ⟨⟨92160000000,97280000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7491 : p2_7491.accept 2 ⟨⟨97280000000,102400000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7473_7506 : f2_7473_7506.accept 2 ⟨⟨92160000000,102400000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_7473 done_p2_7491 (by decide +kernel)
theorem done_f2_7439_7506 : f2_7439_7506.accept 2 ⟨⟨92160000000,102400000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7439_7467 done_f2_7473_7506 (by decide +kernel)
theorem done_f2_7325_7506 : f2_7325_7506.accept 2 ⟨⟨81920000000,102400000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7325_7433 done_f2_7439_7506 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
