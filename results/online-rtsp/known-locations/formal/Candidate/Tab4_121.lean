import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_15571 : p4_15571.accept 4 ⟨⟨122880000000,133120000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15588 : p4_15588.accept 4 ⟨⟨122880000000,133120000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15571_15605 : f4_15571_15605.accept 4 ⟨⟨122880000000,133120000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15571 done_p4_15588 (by decide +kernel)
theorem done_p4_15610 : p4_15610.accept 4 ⟨⟨133120000000,143360000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15638 : p4_15638.accept 4 ⟨⟨133120000000,143360000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15610_15652 : f4_15610_15652.accept 4 ⟨⟨133120000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15610 done_p4_15638 (by decide +kernel)
theorem done_f4_15571_15652 : f4_15571_15652.accept 4 ⟨⟨122880000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15571_15605 done_f4_15610_15652 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
