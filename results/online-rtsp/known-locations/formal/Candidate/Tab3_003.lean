import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_283 : p3_283.accept 3 ⟨⟨10240000000,15360000000⟩,⟨0,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_298 : p3_298.accept 3 ⟨⟨10240000000,15360000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_283_309 : f3_283_309.accept 3 ⟨⟨10240000000,15360000000⟩,⟨0,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_283 done_p3_298 (by decide +kernel)
theorem done_p3_312 : p3_312.accept 3 ⟨⟨15360000000,20480000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_283_318 : f3_283_318.accept 3 ⟨⟨10240000000,20480000000⟩,⟨0,5120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_283_309 done_p3_312 (by decide +kernel)
theorem done_p3_324 : p3_324.accept 3 ⟨⟨10240000000,15360000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_339 : p3_339.accept 3 ⟨⟨10240000000,15360000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_324_350 : f3_324_350.accept 3 ⟨⟨10240000000,15360000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_324 done_p3_339 (by decide +kernel)
theorem done_p3_355 : p3_355.accept 3 ⟨⟨15360000000,20480000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_324_369 : f3_324_369.accept 3 ⟨⟨10240000000,20480000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_324_350 done_p3_355 (by decide +kernel)
theorem done_f3_283_369 : f3_283_369.accept 3 ⟨⟨10240000000,20480000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_283_318 done_f3_324_369 (by decide +kernel)
theorem done_p3_375 : p3_375.accept 3 ⟨⟨10240000000,15360000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_390 : p3_390.accept 3 ⟨⟨10240000000,15360000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_375_401 : f3_375_401.accept 3 ⟨⟨10240000000,15360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_375 done_p3_390 (by decide +kernel)
theorem done_p3_406 : p3_406.accept 3 ⟨⟨15360000000,20480000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_421 : p3_421.accept 3 ⟨⟨15360000000,20480000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_406_432 : f3_406_432.accept 3 ⟨⟨15360000000,20480000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_406 done_p3_421 (by decide +kernel)
theorem done_f3_375_432 : f3_375_432.accept 3 ⟨⟨10240000000,20480000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_375_401 done_f3_406_432 (by decide +kernel)
theorem done_f3_283_432 : f3_283_432.accept 3 ⟨⟨10240000000,20480000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_283_369 done_f3_375_432 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
