import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_13238 : p1_13238.accept 1 ⟨⟨81920000000,87040000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13255 : p1_13255.accept 1 ⟨⟨81920000000,87040000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13238_13266 : f1_13238_13266.accept 1 ⟨⟨81920000000,87040000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13238 done_p1_13255 (by decide +kernel)
theorem done_p1_13271 : p1_13271.accept 1 ⟨⟨87040000000,92160000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13287 : p1_13287.accept 1 ⟨⟨87040000000,92160000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13271_13297 : f1_13271_13297.accept 1 ⟨⟨87040000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13271 done_p1_13287 (by decide +kernel)
theorem done_f1_13238_13297 : f1_13238_13297.accept 1 ⟨⟨81920000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13238_13266 done_f1_13271_13297 (by decide +kernel)
theorem done_p1_13302 : p1_13302.accept 1 ⟨⟨81920000000,87040000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13317 : p1_13317.accept 1 ⟨⟨87040000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13302_13332 : f1_13302_13332.accept 1 ⟨⟨81920000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13302 done_p1_13317 (by decide +kernel)
theorem done_f1_13238_13332 : f1_13238_13332.accept 1 ⟨⟨81920000000,92160000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13238_13297 done_f1_13302_13332 (by decide +kernel)
theorem done_p1_13339 : p1_13339.accept 1 ⟨⟨92160000000,97280000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13363 : p1_13363.accept 1 ⟨⟨97280000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13339_13380 : f1_13339_13380.accept 1 ⟨⟨92160000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13339 done_p1_13363 (by decide +kernel)
theorem done_p1_13385 : p1_13385.accept 1 ⟨⟨92160000000,97280000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13407 : p1_13407.accept 1 ⟨⟨97280000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13385_13411 : f1_13385_13411.accept 1 ⟨⟨92160000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13385 done_p1_13407 (by decide +kernel)
theorem done_f1_13339_13411 : f1_13339_13411.accept 1 ⟨⟨92160000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13339_13380 done_f1_13385_13411 (by decide +kernel)
theorem done_f1_13238_13411 : f1_13238_13411.accept 1 ⟨⟨81920000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13238_13332 done_f1_13339_13411 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
