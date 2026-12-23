import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17683 : p3_17683.accept 3 ⟨⟨102400000000,112640000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17699 : p3_17699.accept 3 ⟨⟨102400000000,112640000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17683_17719 : f3_17683_17719.accept 3 ⟨⟨102400000000,112640000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17683 done_p3_17699 (by decide +kernel)
theorem done_p3_17724 : p3_17724.accept 3 ⟨⟨112640000000,122880000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17747 : p3_17747.accept 3 ⟨⟨112640000000,122880000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17724_17760 : f3_17724_17760.accept 3 ⟨⟨112640000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17724 done_p3_17747 (by decide +kernel)
theorem done_f3_17683_17760 : f3_17683_17760.accept 3 ⟨⟨102400000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17683_17719 done_f3_17724_17760 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
