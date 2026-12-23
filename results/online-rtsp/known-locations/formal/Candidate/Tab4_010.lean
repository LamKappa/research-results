import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_1383 : p4_1383.accept 4 ⟨⟨20480000000,30720000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1405 : p4_1405.accept 4 ⟨⟨30720000000,40960000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1425 : p4_1425.accept 4 ⟨⟨30720000000,40960000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1405_1436 : f4_1405_1436.accept 4 ⟨⟨30720000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1405 done_p4_1425 (by decide +kernel)
theorem done_f4_1383_1436 : f4_1383_1436.accept 4 ⟨⟨20480000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1383 done_f4_1405_1436 (by decide +kernel)
theorem done_p4_1440 : p4_1440.accept 4 ⟨⟨20480000000,30720000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1461 : p4_1461.accept 4 ⟨⟨30720000000,40960000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1476 : p4_1476.accept 4 ⟨⟨30720000000,40960000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1461_1487 : f4_1461_1487.accept 4 ⟨⟨30720000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1461 done_p4_1476 (by decide +kernel)
theorem done_f4_1440_1487 : f4_1440_1487.accept 4 ⟨⟨20480000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1440 done_f4_1461_1487 (by decide +kernel)
theorem done_f4_1383_1487 : f4_1383_1487.accept 4 ⟨⟨20480000000,40960000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1383_1436 done_f4_1440_1487 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
