import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_1296 : p0_1296.accept 0 ⟨⟨10240000000,15360000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1311 : p0_1311.accept 0 ⟨⟨10240000000,15360000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1296_1322 : f0_1296_1322.accept 0 ⟨⟨10240000000,15360000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1296 done_p0_1311 (by decide +kernel)
theorem done_p0_1327 : p0_1327.accept 0 ⟨⟨15360000000,20480000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1342 : p0_1342.accept 0 ⟨⟨15360000000,20480000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1327_1353 : f0_1327_1353.accept 0 ⟨⟨15360000000,20480000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1327 done_p0_1342 (by decide +kernel)
theorem done_f0_1296_1353 : f0_1296_1353.accept 0 ⟨⟨10240000000,20480000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1296_1322 done_f0_1327_1353 (by decide +kernel)
theorem done_p0_1359 : p0_1359.accept 0 ⟨⟨10240000000,15360000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1374 : p0_1374.accept 0 ⟨⟨10240000000,15360000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1359_1385 : f0_1359_1385.accept 0 ⟨⟨10240000000,15360000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1359 done_p0_1374 (by decide +kernel)
theorem done_p0_1390 : p0_1390.accept 0 ⟨⟨15360000000,20480000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1405 : p0_1405.accept 0 ⟨⟨15360000000,20480000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1390_1414 : f0_1390_1414.accept 0 ⟨⟨15360000000,20480000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1390 done_p0_1405 (by decide +kernel)
theorem done_f0_1359_1414 : f0_1359_1414.accept 0 ⟨⟨10240000000,20480000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1359_1385 done_f0_1390_1414 (by decide +kernel)
theorem done_f0_1296_1414 : f0_1296_1414.accept 0 ⟨⟨10240000000,20480000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1296_1353 done_f0_1359_1414 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
