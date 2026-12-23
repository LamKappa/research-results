import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_1040 : p0_1040.accept 0 ⟨⟨10240000000,15360000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1055 : p0_1055.accept 0 ⟨⟨10240000000,15360000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1040_1066 : f0_1040_1066.accept 0 ⟨⟨10240000000,15360000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1040 done_p0_1055 (by decide +kernel)
theorem done_p0_1071 : p0_1071.accept 0 ⟨⟨15360000000,20480000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1086 : p0_1086.accept 0 ⟨⟨15360000000,20480000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1071_1097 : f0_1071_1097.accept 0 ⟨⟨15360000000,20480000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1071 done_p0_1086 (by decide +kernel)
theorem done_f0_1040_1097 : f0_1040_1097.accept 0 ⟨⟨10240000000,20480000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1040_1066 done_f0_1071_1097 (by decide +kernel)
theorem done_p0_1103 : p0_1103.accept 0 ⟨⟨10240000000,15360000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1118 : p0_1118.accept 0 ⟨⟨10240000000,15360000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1103_1129 : f0_1103_1129.accept 0 ⟨⟨10240000000,15360000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1103 done_p0_1118 (by decide +kernel)
theorem done_p0_1134 : p0_1134.accept 0 ⟨⟨15360000000,20480000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1149 : p0_1149.accept 0 ⟨⟨15360000000,20480000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1134_1160 : f0_1134_1160.accept 0 ⟨⟨15360000000,20480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1134 done_p0_1149 (by decide +kernel)
theorem done_f0_1103_1160 : f0_1103_1160.accept 0 ⟨⟨10240000000,20480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1103_1129 done_f0_1134_1160 (by decide +kernel)
theorem done_f0_1040_1160 : f0_1040_1160.accept 0 ⟨⟨10240000000,20480000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1040_1097 done_f0_1103_1160 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
