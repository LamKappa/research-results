import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_14950 : p3_14950.accept 3 ⟨⟨122880000000,143360000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14971 : p3_14971.accept 3 ⟨⟨122880000000,133120000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14994 : p3_14994.accept 3 ⟨⟨133120000000,138240000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15012 : p3_15012.accept 3 ⟨⟨133120000000,135680000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15032 : p3_15032.accept 3 ⟨⟨135680000000,138240000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15012_15051 : f3_15012_15051.accept 3 ⟨⟨133120000000,138240000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15012 done_p3_15032 (by decide +kernel)
theorem done_f3_14994_15051 : f3_14994_15051.accept 3 ⟨⟨133120000000,138240000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14994 done_f3_15012_15051 (by decide +kernel)
theorem done_p3_15055 : p3_15055.accept 3 ⟨⟨138240000000,143360000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15064 : p3_15064.accept 3 ⟨⟨138240000000,140800000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15084 : p3_15084.accept 3 ⟨⟨140800000000,143360000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15064_15094 : f3_15064_15094.accept 3 ⟨⟨138240000000,143360000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15064 done_p3_15084 (by decide +kernel)
theorem done_f3_15055_15094 : f3_15055_15094.accept 3 ⟨⟨138240000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15055 done_f3_15064_15094 (by decide +kernel)
theorem done_f3_14994_15094 : f3_14994_15094.accept 3 ⟨⟨133120000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14994_15051 done_f3_15055_15094 (by decide +kernel)
theorem done_f3_14971_15094 : f3_14971_15094.accept 3 ⟨⟨122880000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14971 done_f3_14994_15094 (by decide +kernel)
theorem done_f3_14950_15094 : f3_14950_15094.accept 3 ⟨⟨122880000000,143360000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14950 done_f3_14971_15094 (by decide +kernel)
theorem done_p3_15098 : p3_15098.accept 3 ⟨⟨143360000000,163840000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15112 : p3_15112.accept 3 ⟨⟨143360000000,163840000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15098_15133 : f3_15098_15133.accept 3 ⟨⟨143360000000,163840000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15098 done_p3_15112 (by decide +kernel)
theorem done_f3_14950_15133 : f3_14950_15133.accept 3 ⟨⟨122880000000,163840000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14950_15094 done_f3_15098_15133 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
