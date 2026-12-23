import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_21473 : p5_21473.accept 5 ⟨⟨92160000000,97280000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21488 : p5_21488.accept 5 ⟨⟨92160000000,97280000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21473_21499 : f5_21473_21499.accept 5 ⟨⟨92160000000,97280000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21473 done_p5_21488 (by decide +kernel)
theorem done_p5_21504 : p5_21504.accept 5 ⟨⟨97280000000,102400000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21519 : p5_21519.accept 5 ⟨⟨97280000000,102400000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21504_21530 : f5_21504_21530.accept 5 ⟨⟨97280000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21504 done_p5_21519 (by decide +kernel)
theorem done_f5_21473_21530 : f5_21473_21530.accept 5 ⟨⟨92160000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21473_21499 done_f5_21504_21530 (by decide +kernel)
theorem done_p5_21536 : p5_21536.accept 5 ⟨⟨92160000000,97280000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21551 : p5_21551.accept 5 ⟨⟨92160000000,97280000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21536_21562 : f5_21536_21562.accept 5 ⟨⟨92160000000,97280000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21536 done_p5_21551 (by decide +kernel)
theorem done_p5_21567 : p5_21567.accept 5 ⟨⟨97280000000,102400000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21582 : p5_21582.accept 5 ⟨⟨97280000000,102400000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21567_21593 : f5_21567_21593.accept 5 ⟨⟨97280000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21567 done_p5_21582 (by decide +kernel)
theorem done_f5_21536_21593 : f5_21536_21593.accept 5 ⟨⟨92160000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21536_21562 done_f5_21567_21593 (by decide +kernel)
theorem done_f5_21473_21593 : f5_21473_21593.accept 5 ⟨⟨92160000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_21473_21530 done_f5_21536_21593 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
