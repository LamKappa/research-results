import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_1088 : p1_1088.accept 1 ⟨⟨10240000000,15360000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1103 : p1_1103.accept 1 ⟨⟨10240000000,15360000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1088_1114 : f1_1088_1114.accept 1 ⟨⟨10240000000,15360000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1088 done_p1_1103 (by decide +kernel)
theorem done_p1_1119 : p1_1119.accept 1 ⟨⟨15360000000,20480000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1134 : p1_1134.accept 1 ⟨⟨15360000000,20480000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1119_1145 : f1_1119_1145.accept 1 ⟨⟨15360000000,20480000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1119 done_p1_1134 (by decide +kernel)
theorem done_f1_1088_1145 : f1_1088_1145.accept 1 ⟨⟨10240000000,20480000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1088_1114 done_f1_1119_1145 (by decide +kernel)
theorem done_p1_1151 : p1_1151.accept 1 ⟨⟨10240000000,15360000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1166 : p1_1166.accept 1 ⟨⟨10240000000,15360000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1151_1177 : f1_1151_1177.accept 1 ⟨⟨10240000000,15360000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1151 done_p1_1166 (by decide +kernel)
theorem done_p1_1182 : p1_1182.accept 1 ⟨⟨15360000000,20480000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1197 : p1_1197.accept 1 ⟨⟨15360000000,20480000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1182_1208 : f1_1182_1208.accept 1 ⟨⟨15360000000,20480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1182 done_p1_1197 (by decide +kernel)
theorem done_f1_1151_1208 : f1_1151_1208.accept 1 ⟨⟨10240000000,20480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1151_1177 done_f1_1182_1208 (by decide +kernel)
theorem done_f1_1088_1208 : f1_1088_1208.accept 1 ⟨⟨10240000000,20480000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1088_1145 done_f1_1151_1208 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
