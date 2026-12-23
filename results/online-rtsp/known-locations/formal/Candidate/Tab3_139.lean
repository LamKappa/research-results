import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17767 : p3_17767.accept 3 ⟨⟨102400000000,107520000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17787 : p3_17787.accept 3 ⟨⟨107520000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17767_17793 : f3_17767_17793.accept 3 ⟨⟨102400000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17767 done_p3_17787 (by decide +kernel)
theorem done_p3_17799 : p3_17799.accept 3 ⟨⟨102400000000,107520000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17826 : p3_17826.accept 3 ⟨⟨107520000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17799_17840 : f3_17799_17840.accept 3 ⟨⟨102400000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17799 done_p3_17826 (by decide +kernel)
theorem done_f3_17767_17840 : f3_17767_17840.accept 3 ⟨⟨102400000000,112640000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17767_17793 done_f3_17799_17840 (by decide +kernel)
theorem done_p3_17845 : p3_17845.accept 3 ⟨⟨112640000000,122880000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17866 : p3_17866.accept 3 ⟨⟨112640000000,122880000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17845_17883 : f3_17845_17883.accept 3 ⟨⟨112640000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17845 done_p3_17866 (by decide +kernel)
theorem done_f3_17767_17883 : f3_17767_17883.accept 3 ⟨⟨102400000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17767_17840 done_f3_17845_17883 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
