import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9052 : p0_9052.accept 0 ⟨⟨163200000000,163360000000⟩,⟨960000000,1040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9065 : p0_9065.accept 0 ⟨⟨163200000000,163360000000⟩,⟨1040000000,1120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9052_9080 : f0_9052_9080.accept 0 ⟨⟨163200000000,163360000000⟩,⟨960000000,1120000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9052 done_p0_9065 (by decide +kernel)
theorem done_p0_9081 : p0_9081.accept 0 ⟨⟨163360000000,163520000000⟩,⟨960000000,1120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9052_9081 : f0_9052_9081.accept 0 ⟨⟨163200000000,163520000000⟩,⟨960000000,1120000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9052_9080 done_p0_9081 (by decide +kernel)
theorem done_p0_9087 : p0_9087.accept 0 ⟨⟨163200000000,163280000000⟩,⟨1120000000,1200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9095 : p0_9095.accept 0 ⟨⟨163280000000,163360000000⟩,⟨1120000000,1200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9087_9114 : f0_9087_9114.accept 0 ⟨⟨163200000000,163360000000⟩,⟨1120000000,1200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9087 done_p0_9095 (by decide +kernel)
theorem done_p0_9118 : p0_9118.accept 0 ⟨⟨163200000000,163360000000⟩,⟨1200000000,1280000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9087_9125 : f0_9087_9125.accept 0 ⟨⟨163200000000,163360000000⟩,⟨1120000000,1280000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9087_9114 done_p0_9118 (by decide +kernel)
theorem done_p0_9126 : p0_9126.accept 0 ⟨⟨163360000000,163520000000⟩,⟨1120000000,1280000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9087_9126 : f0_9087_9126.accept 0 ⟨⟨163200000000,163520000000⟩,⟨1120000000,1280000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9087_9125 done_p0_9126 (by decide +kernel)
theorem done_f0_9052_9126 : f0_9052_9126.accept 0 ⟨⟨163200000000,163520000000⟩,⟨960000000,1280000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9052_9081 done_f0_9087_9126 (by decide +kernel)
theorem done_p0_9127 : p0_9127.accept 0 ⟨⟨163520000000,163840000000⟩,⟨960000000,1280000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9052_9127 : f0_9052_9127.accept 0 ⟨⟨163200000000,163840000000⟩,⟨960000000,1280000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9052_9126 done_p0_9127 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
