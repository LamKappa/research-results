import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7066 : p5_7066.accept 5 ⟨⟨25600000000,28160000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7081 : p5_7081.accept 5 ⟨⟨25600000000,28160000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7066_7092 : f5_7066_7092.accept 5 ⟨⟨25600000000,28160000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7066 done_p5_7081 (by decide +kernel)
theorem done_p5_7097 : p5_7097.accept 5 ⟨⟨28160000000,30720000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7112 : p5_7112.accept 5 ⟨⟨28160000000,30720000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7097_7123 : f5_7097_7123.accept 5 ⟨⟨28160000000,30720000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7097 done_p5_7112 (by decide +kernel)
theorem done_f5_7066_7123 : f5_7066_7123.accept 5 ⟨⟨25600000000,30720000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7066_7092 done_f5_7097_7123 (by decide +kernel)
theorem done_p5_7129 : p5_7129.accept 5 ⟨⟨25600000000,28160000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7144 : p5_7144.accept 5 ⟨⟨25600000000,28160000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7129_7155 : f5_7129_7155.accept 5 ⟨⟨25600000000,28160000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7129 done_p5_7144 (by decide +kernel)
theorem done_p5_7160 : p5_7160.accept 5 ⟨⟨28160000000,30720000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7175 : p5_7175.accept 5 ⟨⟨28160000000,30720000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7160_7186 : f5_7160_7186.accept 5 ⟨⟨28160000000,30720000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7160 done_p5_7175 (by decide +kernel)
theorem done_f5_7129_7186 : f5_7129_7186.accept 5 ⟨⟨25600000000,30720000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7129_7155 done_f5_7160_7186 (by decide +kernel)
theorem done_f5_7066_7186 : f5_7066_7186.accept 5 ⟨⟨25600000000,30720000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7066_7123 done_f5_7129_7186 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
