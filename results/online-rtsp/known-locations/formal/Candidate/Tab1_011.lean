import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_1344 : p1_1344.accept 1 ⟨⟨10240000000,15360000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1359 : p1_1359.accept 1 ⟨⟨10240000000,15360000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1344_1370 : f1_1344_1370.accept 1 ⟨⟨10240000000,15360000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1344 done_p1_1359 (by decide +kernel)
theorem done_p1_1375 : p1_1375.accept 1 ⟨⟨15360000000,20480000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1390 : p1_1390.accept 1 ⟨⟨15360000000,20480000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1375_1401 : f1_1375_1401.accept 1 ⟨⟨15360000000,20480000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1375 done_p1_1390 (by decide +kernel)
theorem done_f1_1344_1401 : f1_1344_1401.accept 1 ⟨⟨10240000000,20480000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1344_1370 done_f1_1375_1401 (by decide +kernel)
theorem done_p1_1407 : p1_1407.accept 1 ⟨⟨10240000000,15360000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1422 : p1_1422.accept 1 ⟨⟨10240000000,15360000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1407_1433 : f1_1407_1433.accept 1 ⟨⟨10240000000,15360000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1407 done_p1_1422 (by decide +kernel)
theorem done_p1_1438 : p1_1438.accept 1 ⟨⟨15360000000,20480000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1453 : p1_1453.accept 1 ⟨⟨15360000000,20480000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1438_1464 : f1_1438_1464.accept 1 ⟨⟨15360000000,20480000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1438 done_p1_1453 (by decide +kernel)
theorem done_f1_1407_1464 : f1_1407_1464.accept 1 ⟨⟨10240000000,20480000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1407_1433 done_f1_1438_1464 (by decide +kernel)
theorem done_f1_1344_1464 : f1_1344_1464.accept 1 ⟨⟨10240000000,20480000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1344_1401 done_f1_1407_1464 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
