import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4972 : p5_4972.accept 5 ⟨⟨25600000000,28160000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4987 : p5_4987.accept 5 ⟨⟨25600000000,28160000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4972_4998 : f5_4972_4998.accept 5 ⟨⟨25600000000,28160000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4972 done_p5_4987 (by decide +kernel)
theorem done_p5_5002 : p5_5002.accept 5 ⟨⟨28160000000,30720000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4972_5021 : f5_4972_5021.accept 5 ⟨⟨25600000000,30720000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4972_4998 done_p5_5002 (by decide +kernel)
theorem done_p5_5027 : p5_5027.accept 5 ⟨⟨25600000000,28160000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5042 : p5_5042.accept 5 ⟨⟨25600000000,28160000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5027_5053 : f5_5027_5053.accept 5 ⟨⟨25600000000,28160000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5027 done_p5_5042 (by decide +kernel)
theorem done_p5_5058 : p5_5058.accept 5 ⟨⟨28160000000,30720000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5073 : p5_5073.accept 5 ⟨⟨28160000000,30720000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5058_5084 : f5_5058_5084.accept 5 ⟨⟨28160000000,30720000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5058 done_p5_5073 (by decide +kernel)
theorem done_f5_5027_5084 : f5_5027_5084.accept 5 ⟨⟨25600000000,30720000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5027_5053 done_f5_5058_5084 (by decide +kernel)
theorem done_f5_4972_5084 : f5_4972_5084.accept 5 ⟨⟨25600000000,30720000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4972_5021 done_f5_5027_5084 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
