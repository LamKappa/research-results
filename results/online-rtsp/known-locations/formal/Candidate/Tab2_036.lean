import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4180 : p2_4180.accept 2 ⟨⟨102400000000,107520000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4194 : p2_4194.accept 2 ⟨⟨107520000000,112640000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4206 : p2_4206.accept 2 ⟨⟨107520000000,110080000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4216 : p2_4216.accept 2 ⟨⟨110080000000,112640000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4206_4235 : f2_4206_4235.accept 2 ⟨⟨107520000000,112640000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4206 done_p2_4216 (by decide +kernel)
theorem done_f2_4194_4235 : f2_4194_4235.accept 2 ⟨⟨107520000000,112640000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4194 done_f2_4206_4235 (by decide +kernel)
theorem done_f2_4180_4235 : f2_4180_4235.accept 2 ⟨⟨102400000000,112640000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4180 done_f2_4194_4235 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
