import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_1086 : p3_1086.accept 3 ⟨⟨10240000000,15360000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1101 : p3_1101.accept 3 ⟨⟨10240000000,15360000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1086_1112 : f3_1086_1112.accept 3 ⟨⟨10240000000,15360000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1086 done_p3_1101 (by decide +kernel)
theorem done_p3_1117 : p3_1117.accept 3 ⟨⟨15360000000,20480000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1132 : p3_1132.accept 3 ⟨⟨15360000000,20480000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1117_1143 : f3_1117_1143.accept 3 ⟨⟨15360000000,20480000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1117 done_p3_1132 (by decide +kernel)
theorem done_f3_1086_1143 : f3_1086_1143.accept 3 ⟨⟨10240000000,20480000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1086_1112 done_f3_1117_1143 (by decide +kernel)
theorem done_p3_1149 : p3_1149.accept 3 ⟨⟨10240000000,15360000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1164 : p3_1164.accept 3 ⟨⟨10240000000,15360000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1149_1175 : f3_1149_1175.accept 3 ⟨⟨10240000000,15360000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1149 done_p3_1164 (by decide +kernel)
theorem done_p3_1180 : p3_1180.accept 3 ⟨⟨15360000000,20480000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1195 : p3_1195.accept 3 ⟨⟨15360000000,20480000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1180_1206 : f3_1180_1206.accept 3 ⟨⟨15360000000,20480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1180 done_p3_1195 (by decide +kernel)
theorem done_f3_1149_1206 : f3_1149_1206.accept 3 ⟨⟨10240000000,20480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1149_1175 done_f3_1180_1206 (by decide +kernel)
theorem done_f3_1086_1206 : f3_1086_1206.accept 3 ⟨⟨10240000000,20480000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1086_1143 done_f3_1149_1206 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
