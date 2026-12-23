import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_1343 : p3_1343.accept 3 ⟨⟨10240000000,15360000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1358 : p3_1358.accept 3 ⟨⟨10240000000,15360000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1343_1369 : f3_1343_1369.accept 3 ⟨⟨10240000000,15360000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1343 done_p3_1358 (by decide +kernel)
theorem done_p3_1374 : p3_1374.accept 3 ⟨⟨15360000000,20480000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1389 : p3_1389.accept 3 ⟨⟨15360000000,20480000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1374_1400 : f3_1374_1400.accept 3 ⟨⟨15360000000,20480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1374 done_p3_1389 (by decide +kernel)
theorem done_f3_1343_1400 : f3_1343_1400.accept 3 ⟨⟨10240000000,20480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1343_1369 done_f3_1374_1400 (by decide +kernel)
theorem done_p3_1406 : p3_1406.accept 3 ⟨⟨10240000000,15360000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1421 : p3_1421.accept 3 ⟨⟨10240000000,15360000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1406_1432 : f3_1406_1432.accept 3 ⟨⟨10240000000,15360000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1406 done_p3_1421 (by decide +kernel)
theorem done_p3_1437 : p3_1437.accept 3 ⟨⟨15360000000,20480000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1452 : p3_1452.accept 3 ⟨⟨15360000000,20480000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1437_1463 : f3_1437_1463.accept 3 ⟨⟨15360000000,20480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1437 done_p3_1452 (by decide +kernel)
theorem done_f3_1406_1463 : f3_1406_1463.accept 3 ⟨⟨10240000000,20480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1406_1432 done_f3_1437_1463 (by decide +kernel)
theorem done_f3_1343_1463 : f3_1343_1463.accept 3 ⟨⟨10240000000,20480000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1343_1400 done_f3_1406_1463 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
