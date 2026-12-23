import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_1217 : p1_1217.accept 1 ⟨⟨10240000000,15360000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1232 : p1_1232.accept 1 ⟨⟨10240000000,15360000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1217_1243 : f1_1217_1243.accept 1 ⟨⟨10240000000,15360000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1217 done_p1_1232 (by decide +kernel)
theorem done_p1_1248 : p1_1248.accept 1 ⟨⟨15360000000,20480000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1263 : p1_1263.accept 1 ⟨⟨15360000000,20480000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1248_1274 : f1_1248_1274.accept 1 ⟨⟨15360000000,20480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1248 done_p1_1263 (by decide +kernel)
theorem done_f1_1217_1274 : f1_1217_1274.accept 1 ⟨⟨10240000000,20480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1217_1243 done_f1_1248_1274 (by decide +kernel)
theorem done_p1_1280 : p1_1280.accept 1 ⟨⟨10240000000,15360000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1295 : p1_1295.accept 1 ⟨⟨10240000000,15360000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1280_1306 : f1_1280_1306.accept 1 ⟨⟨10240000000,15360000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1280 done_p1_1295 (by decide +kernel)
theorem done_p1_1311 : p1_1311.accept 1 ⟨⟨15360000000,20480000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1326 : p1_1326.accept 1 ⟨⟨15360000000,20480000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1311_1337 : f1_1311_1337.accept 1 ⟨⟨15360000000,20480000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1311 done_p1_1326 (by decide +kernel)
theorem done_f1_1280_1337 : f1_1280_1337.accept 1 ⟨⟨10240000000,20480000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1280_1306 done_f1_1311_1337 (by decide +kernel)
theorem done_f1_1217_1337 : f1_1217_1337.accept 1 ⟨⟨10240000000,20480000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1217_1274 done_f1_1280_1337 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
