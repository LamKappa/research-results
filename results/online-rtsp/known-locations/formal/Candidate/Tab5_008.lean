import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_1040 : p5_1040.accept 5 ⟨⟨10240000000,12800000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1055 : p5_1055.accept 5 ⟨⟨10240000000,12800000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1040_1066 : f5_1040_1066.accept 5 ⟨⟨10240000000,12800000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1040 done_p5_1055 (by decide +kernel)
theorem done_p5_1071 : p5_1071.accept 5 ⟨⟨12800000000,15360000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1086 : p5_1086.accept 5 ⟨⟨12800000000,15360000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1071_1097 : f5_1071_1097.accept 5 ⟨⟨12800000000,15360000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1071 done_p5_1086 (by decide +kernel)
theorem done_f5_1040_1097 : f5_1040_1097.accept 5 ⟨⟨10240000000,15360000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1040_1066 done_f5_1071_1097 (by decide +kernel)
theorem done_p5_1103 : p5_1103.accept 5 ⟨⟨10240000000,12800000000⟩,⟨7680000000,8960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1118 : p5_1118.accept 5 ⟨⟨10240000000,12800000000⟩,⟨8960000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1103_1129 : f5_1103_1129.accept 5 ⟨⟨10240000000,12800000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1103 done_p5_1118 (by decide +kernel)
theorem done_p5_1134 : p5_1134.accept 5 ⟨⟨12800000000,15360000000⟩,⟨7680000000,8960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1149 : p5_1149.accept 5 ⟨⟨12800000000,15360000000⟩,⟨8960000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1134_1160 : f5_1134_1160.accept 5 ⟨⟨12800000000,15360000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1134 done_p5_1149 (by decide +kernel)
theorem done_f5_1103_1160 : f5_1103_1160.accept 5 ⟨⟨10240000000,15360000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1103_1129 done_f5_1134_1160 (by decide +kernel)
theorem done_f5_1040_1160 : f5_1040_1160.accept 5 ⟨⟨10240000000,15360000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_1040_1097 done_f5_1103_1160 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
