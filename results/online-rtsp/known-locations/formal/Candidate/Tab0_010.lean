import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_1169 : p0_1169.accept 0 ⟨⟨10240000000,15360000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1184 : p0_1184.accept 0 ⟨⟨10240000000,15360000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1169_1195 : f0_1169_1195.accept 0 ⟨⟨10240000000,15360000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1169 done_p0_1184 (by decide +kernel)
theorem done_p0_1200 : p0_1200.accept 0 ⟨⟨15360000000,20480000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1215 : p0_1215.accept 0 ⟨⟨15360000000,20480000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1200_1226 : f0_1200_1226.accept 0 ⟨⟨15360000000,20480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1200 done_p0_1215 (by decide +kernel)
theorem done_f0_1169_1226 : f0_1169_1226.accept 0 ⟨⟨10240000000,20480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1169_1195 done_f0_1200_1226 (by decide +kernel)
theorem done_p0_1232 : p0_1232.accept 0 ⟨⟨10240000000,15360000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1247 : p0_1247.accept 0 ⟨⟨10240000000,15360000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1232_1258 : f0_1232_1258.accept 0 ⟨⟨10240000000,15360000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1232 done_p0_1247 (by decide +kernel)
theorem done_p0_1263 : p0_1263.accept 0 ⟨⟨15360000000,20480000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1278 : p0_1278.accept 0 ⟨⟨15360000000,20480000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1263_1289 : f0_1263_1289.accept 0 ⟨⟨15360000000,20480000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1263 done_p0_1278 (by decide +kernel)
theorem done_f0_1232_1289 : f0_1232_1289.accept 0 ⟨⟨10240000000,20480000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1232_1258 done_f0_1263_1289 (by decide +kernel)
theorem done_f0_1169_1289 : f0_1169_1289.accept 0 ⟨⟨10240000000,20480000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1169_1226 done_f0_1232_1289 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
