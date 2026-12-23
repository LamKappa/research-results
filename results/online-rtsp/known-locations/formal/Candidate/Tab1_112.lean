import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_13523 : p1_13523.accept 1 ⟨⟨102400000000,112640000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13544 : p1_13544.accept 1 ⟨⟨102400000000,112640000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13523_13555 : f1_13523_13555.accept 1 ⟨⟨102400000000,112640000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13523 done_p1_13544 (by decide +kernel)
theorem done_p1_13560 : p1_13560.accept 1 ⟨⟨112640000000,122880000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13575 : p1_13575.accept 1 ⟨⟨112640000000,122880000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13560_13586 : f1_13560_13586.accept 1 ⟨⟨112640000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13560 done_p1_13575 (by decide +kernel)
theorem done_f1_13523_13586 : f1_13523_13586.accept 1 ⟨⟨102400000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13523_13555 done_f1_13560_13586 (by decide +kernel)
theorem done_p1_13593 : p1_13593.accept 1 ⟨⟨102400000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13617 : p1_13617.accept 1 ⟨⟨102400000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13593_13628 : f1_13593_13628.accept 1 ⟨⟨102400000000,112640000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13593 done_p1_13617 (by decide +kernel)
theorem done_p1_13633 : p1_13633.accept 1 ⟨⟨112640000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13593_13653 : f1_13593_13653.accept 1 ⟨⟨102400000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13593_13628 done_p1_13633 (by decide +kernel)
theorem done_f1_13523_13653 : f1_13523_13653.accept 1 ⟨⟨102400000000,122880000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13523_13586 done_f1_13593_13653 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
