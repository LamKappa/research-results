import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_958 : p3_958.accept 3 ⟨⟨10240000000,15360000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_973 : p3_973.accept 3 ⟨⟨10240000000,15360000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_958_984 : f3_958_984.accept 3 ⟨⟨10240000000,15360000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_958 done_p3_973 (by decide +kernel)
theorem done_p3_989 : p3_989.accept 3 ⟨⟨15360000000,20480000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1004 : p3_1004.accept 3 ⟨⟨15360000000,20480000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_989_1015 : f3_989_1015.accept 3 ⟨⟨15360000000,20480000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_989 done_p3_1004 (by decide +kernel)
theorem done_f3_958_1015 : f3_958_1015.accept 3 ⟨⟨10240000000,20480000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_958_984 done_f3_989_1015 (by decide +kernel)
theorem done_p3_1021 : p3_1021.accept 3 ⟨⟨10240000000,15360000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1036 : p3_1036.accept 3 ⟨⟨10240000000,15360000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1021_1047 : f3_1021_1047.accept 3 ⟨⟨10240000000,15360000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1021 done_p3_1036 (by decide +kernel)
theorem done_p3_1052 : p3_1052.accept 3 ⟨⟨15360000000,20480000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1067 : p3_1067.accept 3 ⟨⟨15360000000,20480000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1052_1078 : f3_1052_1078.accept 3 ⟨⟨15360000000,20480000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1052 done_p3_1067 (by decide +kernel)
theorem done_f3_1021_1078 : f3_1021_1078.accept 3 ⟨⟨10240000000,20480000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1021_1047 done_f3_1052_1078 (by decide +kernel)
theorem done_f3_958_1078 : f3_958_1078.accept 3 ⟨⟨10240000000,20480000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_958_1015 done_f3_1021_1078 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
