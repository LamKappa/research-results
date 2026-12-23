import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24066 : p4_24066.accept 4 ⟨⟨102400000000,107520000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24086 : p4_24086.accept 4 ⟨⟨107520000000,112640000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24066_24097 : f4_24066_24097.accept 4 ⟨⟨102400000000,112640000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24066 done_p4_24086 (by decide +kernel)
theorem done_p4_24102 : p4_24102.accept 4 ⟨⟨102400000000,107520000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24122 : p4_24122.accept 4 ⟨⟨107520000000,112640000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24102_24134 : f4_24102_24134.accept 4 ⟨⟨102400000000,112640000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24102 done_p4_24122 (by decide +kernel)
theorem done_f4_24066_24134 : f4_24066_24134.accept 4 ⟨⟨102400000000,112640000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24066_24097 done_f4_24102_24134 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
