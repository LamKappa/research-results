import Candidate.Sheet3_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_21307 : p3_21307.accept 3 ⟨⟨122880000000,133120000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21324 : p3_21324.accept 3 ⟨⟨122880000000,128000000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21349 : p3_21349.accept 3 ⟨⟨128000000000,133120000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21324_21353 : f3_21324_21353.accept 3 ⟨⟨122880000000,133120000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_21324 done_p3_21349 (by decide +kernel)
theorem done_f3_21307_21353 : f3_21307_21353.accept 3 ⟨⟨122880000000,133120000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21307 done_f3_21324_21353 (by decide +kernel)
theorem done_p3_21358 : p3_21358.accept 3 ⟨⟨133120000000,143360000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21373 : p3_21373.accept 3 ⟨⟨133120000000,143360000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21358_21384 : f3_21358_21384.accept 3 ⟨⟨133120000000,143360000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21358 done_p3_21373 (by decide +kernel)
theorem done_f3_21307_21384 : f3_21307_21384.accept 3 ⟨⟨122880000000,143360000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_21307_21353 done_f3_21358_21384 (by decide +kernel)
theorem done_p3_21389 : p3_21389.accept 3 ⟨⟨122880000000,133120000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21411 : p3_21411.accept 3 ⟨⟨122880000000,133120000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21389_21436 : f3_21389_21436.accept 3 ⟨⟨122880000000,133120000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21389 done_p3_21411 (by decide +kernel)
theorem done_p3_21441 : p3_21441.accept 3 ⟨⟨133120000000,143360000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21456 : p3_21456.accept 3 ⟨⟨133120000000,143360000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21441_21477 : f3_21441_21477.accept 3 ⟨⟨133120000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21441 done_p3_21456 (by decide +kernel)
theorem done_f3_21389_21477 : f3_21389_21477.accept 3 ⟨⟨122880000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_21389_21436 done_f3_21441_21477 (by decide +kernel)
theorem done_f3_21307_21477 : f3_21307_21477.accept 3 ⟨⟨122880000000,143360000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_21307_21384 done_f3_21389_21477 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
