import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_1266 : p4_1266.accept 4 ⟨⟨20480000000,30720000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1287 : p4_1287.accept 4 ⟨⟨30720000000,40960000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1308 : p4_1308.accept 4 ⟨⟨30720000000,40960000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1287_1325 : f4_1287_1325.accept 4 ⟨⟨30720000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1287 done_p4_1308 (by decide +kernel)
theorem done_f4_1266_1325 : f4_1266_1325.accept 4 ⟨⟨20480000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1266 done_f4_1287_1325 (by decide +kernel)
theorem done_p4_1329 : p4_1329.accept 4 ⟨⟨20480000000,30720000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1350 : p4_1350.accept 4 ⟨⟨30720000000,40960000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1366 : p4_1366.accept 4 ⟨⟨30720000000,40960000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1350_1378 : f4_1350_1378.accept 4 ⟨⟨30720000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1350 done_p4_1366 (by decide +kernel)
theorem done_f4_1329_1378 : f4_1329_1378.accept 4 ⟨⟨20480000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1329 done_f4_1350_1378 (by decide +kernel)
theorem done_f4_1266_1378 : f4_1266_1378.accept 4 ⟨⟨20480000000,40960000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1266_1325 done_f4_1329_1378 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
