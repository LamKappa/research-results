import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_7514 : p2_7514.accept 2 ⟨⟨102400000000,107520000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7536 : p2_7536.accept 2 ⟨⟨107520000000,112640000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7551 : p2_7551.accept 2 ⟨⟨107520000000,112640000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7536_7562 : f2_7536_7562.accept 2 ⟨⟨107520000000,112640000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7536 done_p2_7551 (by decide +kernel)
theorem done_f2_7514_7562 : f2_7514_7562.accept 2 ⟨⟨102400000000,112640000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_7514 done_f2_7536_7562 (by decide +kernel)
theorem done_p2_7567 : p2_7567.accept 2 ⟨⟨102400000000,107520000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7595 : p2_7595.accept 2 ⟨⟨107520000000,112640000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7610 : p2_7610.accept 2 ⟨⟨107520000000,112640000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7595_7625 : f2_7595_7625.accept 2 ⟨⟨107520000000,112640000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7595 done_p2_7610 (by decide +kernel)
theorem done_f2_7567_7625 : f2_7567_7625.accept 2 ⟨⟨102400000000,112640000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_7567 done_f2_7595_7625 (by decide +kernel)
theorem done_f2_7514_7625 : f2_7514_7625.accept 2 ⟨⟨102400000000,112640000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7514_7562 done_f2_7567_7625 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
