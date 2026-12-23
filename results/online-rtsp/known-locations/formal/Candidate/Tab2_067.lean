import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_7759 : p2_7759.accept 2 ⟨⟨102400000000,107520000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7783 : p2_7783.accept 2 ⟨⟨107520000000,112640000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7798 : p2_7798.accept 2 ⟨⟨107520000000,112640000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7783_7809 : f2_7783_7809.accept 2 ⟨⟨107520000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7783 done_p2_7798 (by decide +kernel)
theorem done_f2_7759_7809 : f2_7759_7809.accept 2 ⟨⟨102400000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_7759 done_f2_7783_7809 (by decide +kernel)
theorem done_p2_7814 : p2_7814.accept 2 ⟨⟨102400000000,107520000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7840 : p2_7840.accept 2 ⟨⟨107520000000,112640000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7855 : p2_7855.accept 2 ⟨⟨107520000000,112640000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7840_7868 : f2_7840_7868.accept 2 ⟨⟨107520000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7840 done_p2_7855 (by decide +kernel)
theorem done_f2_7814_7868 : f2_7814_7868.accept 2 ⟨⟨102400000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_7814 done_f2_7840_7868 (by decide +kernel)
theorem done_f2_7759_7868 : f2_7759_7868.accept 2 ⟨⟨102400000000,112640000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7759_7809 done_f2_7814_7868 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
