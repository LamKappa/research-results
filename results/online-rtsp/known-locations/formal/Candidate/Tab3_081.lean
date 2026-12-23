import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_10605 : p3_10605.accept 3 ⟨⟨71680000000,76800000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10629 : p3_10629.accept 3 ⟨⟨71680000000,74240000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10643 : p3_10643.accept 3 ⟨⟨74240000000,76800000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10629_10656 : f3_10629_10656.accept 3 ⟨⟨71680000000,76800000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10629 done_p3_10643 (by decide +kernel)
theorem done_f3_10605_10656 : f3_10605_10656.accept 3 ⟨⟨71680000000,76800000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10605 done_f3_10629_10656 (by decide +kernel)
theorem done_p3_10661 : p3_10661.accept 3 ⟨⟨76800000000,81920000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10677 : p3_10677.accept 3 ⟨⟨76800000000,81920000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10661_10697 : f3_10661_10697.accept 3 ⟨⟨76800000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10661 done_p3_10677 (by decide +kernel)
theorem done_f3_10605_10697 : f3_10605_10697.accept 3 ⟨⟨71680000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10605_10656 done_f3_10661_10697 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
