import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_25283 : p4_25283.accept 4 ⟨⟨143360000000,148480000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25303 : p4_25303.accept 4 ⟨⟨148480000000,153600000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25283_25319 : f4_25283_25319.accept 4 ⟨⟨143360000000,153600000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_25283 done_p4_25303 (by decide +kernel)
theorem done_p4_25325 : p4_25325.accept 4 ⟨⟨143360000000,148480000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25348 : p4_25348.accept 4 ⟨⟨148480000000,153600000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25325_25362 : f4_25325_25362.accept 4 ⟨⟨143360000000,153600000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_25325 done_p4_25348 (by decide +kernel)
theorem done_f4_25283_25362 : f4_25283_25362.accept 4 ⟨⟨143360000000,153600000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_25283_25319 done_f4_25325_25362 (by decide +kernel)
theorem done_p4_25367 : p4_25367.accept 4 ⟨⟨153600000000,163840000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25390 : p4_25390.accept 4 ⟨⟨153600000000,163840000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25367_25405 : f4_25367_25405.accept 4 ⟨⟨153600000000,163840000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25367 done_p4_25390 (by decide +kernel)
theorem done_f4_25283_25405 : f4_25283_25405.accept 4 ⟨⟨143360000000,163840000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25283_25362 done_f4_25367_25405 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
