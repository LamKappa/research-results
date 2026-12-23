import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4941 : p4_4941.accept 4 ⟨⟨71680000000,76800000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4964 : p4_4964.accept 4 ⟨⟨76800000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4941_4985 : f4_4941_4985.accept 4 ⟨⟨71680000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4941 done_p4_4964 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
