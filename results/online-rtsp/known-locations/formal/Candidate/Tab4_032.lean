import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4173 : p4_4173.accept 4 ⟨⟨71680000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4191 : p4_4191.accept 4 ⟨⟨71680000000,76800000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4207 : p4_4207.accept 4 ⟨⟨76800000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4191_4215 : f4_4191_4215.accept 4 ⟨⟨71680000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4191 done_p4_4207 (by decide +kernel)
theorem done_f4_4173_4215 : f4_4173_4215.accept 4 ⟨⟨71680000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4173 done_f4_4191_4215 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
