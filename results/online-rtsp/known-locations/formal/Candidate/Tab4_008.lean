import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_1086 : p4_1086.accept 4 ⟨⟨20480000000,30720000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1101 : p4_1101.accept 4 ⟨⟨20480000000,30720000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1086_1112 : f4_1086_1112.accept 4 ⟨⟨20480000000,30720000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1086 done_p4_1101 (by decide +kernel)
theorem done_p4_1117 : p4_1117.accept 4 ⟨⟨30720000000,35840000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1134 : p4_1134.accept 4 ⟨⟨35840000000,40960000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1117_1150 : f4_1117_1150.accept 4 ⟨⟨30720000000,40960000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1117 done_p4_1134 (by decide +kernel)
theorem done_p4_1154 : p4_1154.accept 4 ⟨⟨30720000000,40960000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1117_1175 : f4_1117_1175.accept 4 ⟨⟨30720000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1117_1150 done_p4_1154 (by decide +kernel)
theorem done_f4_1086_1175 : f4_1086_1175.accept 4 ⟨⟨20480000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1086_1112 done_f4_1117_1175 (by decide +kernel)
theorem done_p4_1179 : p4_1179.accept 4 ⟨⟨20480000000,30720000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1198 : p4_1198.accept 4 ⟨⟨20480000000,30720000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1179_1205 : f4_1179_1205.accept 4 ⟨⟨20480000000,30720000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1179 done_p4_1198 (by decide +kernel)
theorem done_p4_1210 : p4_1210.accept 4 ⟨⟨30720000000,35840000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1223 : p4_1223.accept 4 ⟨⟨35840000000,40960000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1210_1237 : f4_1210_1237.accept 4 ⟨⟨30720000000,40960000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1210 done_p4_1223 (by decide +kernel)
theorem done_p4_1243 : p4_1243.accept 4 ⟨⟨30720000000,40960000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1210_1260 : f4_1210_1260.accept 4 ⟨⟨30720000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1210_1237 done_p4_1243 (by decide +kernel)
theorem done_f4_1179_1260 : f4_1179_1260.accept 4 ⟨⟨20480000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1179_1205 done_f4_1210_1260 (by decide +kernel)
theorem done_f4_1086_1260 : f4_1086_1260.accept 4 ⟨⟨20480000000,40960000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1086_1175 done_f4_1179_1260 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
