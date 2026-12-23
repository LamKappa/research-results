import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5262 : p3_5262.accept 3 ⟨⟨20480000000,25600000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5277 : p3_5277.accept 3 ⟨⟨20480000000,25600000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5262_5286 : f3_5262_5286.accept 3 ⟨⟨20480000000,25600000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5262 done_p3_5277 (by decide +kernel)
theorem done_p3_5291 : p3_5291.accept 3 ⟨⟨25600000000,30720000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5306 : p3_5306.accept 3 ⟨⟨25600000000,30720000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5291_5317 : f3_5291_5317.accept 3 ⟨⟨25600000000,30720000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5291 done_p3_5306 (by decide +kernel)
theorem done_f3_5262_5317 : f3_5262_5317.accept 3 ⟨⟨20480000000,30720000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5262_5286 done_f3_5291_5317 (by decide +kernel)
theorem done_p3_5322 : p3_5322.accept 3 ⟨⟨20480000000,25600000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5348 : p3_5348.accept 3 ⟨⟨25600000000,30720000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5363 : p3_5363.accept 3 ⟨⟨25600000000,30720000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5348_5374 : f3_5348_5374.accept 3 ⟨⟨25600000000,30720000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5348 done_p3_5363 (by decide +kernel)
theorem done_f3_5322_5374 : f3_5322_5374.accept 3 ⟨⟨20480000000,30720000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_5322 done_f3_5348_5374 (by decide +kernel)
theorem done_f3_5262_5374 : f3_5262_5374.accept 3 ⟨⟨20480000000,30720000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5262_5317 done_f3_5322_5374 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
