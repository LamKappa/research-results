import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_21348 : p5_21348.accept 5 ⟨⟨81920000000,87040000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21363 : p5_21363.accept 5 ⟨⟨81920000000,87040000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21348_21374 : f5_21348_21374.accept 5 ⟨⟨81920000000,87040000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21348 done_p5_21363 (by decide +kernel)
theorem done_p5_21379 : p5_21379.accept 5 ⟨⟨87040000000,92160000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21394 : p5_21394.accept 5 ⟨⟨87040000000,92160000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21379_21405 : f5_21379_21405.accept 5 ⟨⟨87040000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21379 done_p5_21394 (by decide +kernel)
theorem done_f5_21348_21405 : f5_21348_21405.accept 5 ⟨⟨81920000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21348_21374 done_f5_21379_21405 (by decide +kernel)
theorem done_p5_21411 : p5_21411.accept 5 ⟨⟨81920000000,87040000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21426 : p5_21426.accept 5 ⟨⟨81920000000,87040000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21411_21437 : f5_21411_21437.accept 5 ⟨⟨81920000000,87040000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21411 done_p5_21426 (by decide +kernel)
theorem done_p5_21442 : p5_21442.accept 5 ⟨⟨87040000000,92160000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21457 : p5_21457.accept 5 ⟨⟨87040000000,92160000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21442_21466 : f5_21442_21466.accept 5 ⟨⟨87040000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21442 done_p5_21457 (by decide +kernel)
theorem done_f5_21411_21466 : f5_21411_21466.accept 5 ⟨⟨81920000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21411_21437 done_f5_21442_21466 (by decide +kernel)
theorem done_f5_21348_21466 : f5_21348_21466.accept 5 ⟨⟨81920000000,92160000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_21348_21405 done_f5_21411_21466 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
