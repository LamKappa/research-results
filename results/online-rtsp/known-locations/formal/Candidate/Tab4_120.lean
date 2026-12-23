import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_15455 : p4_15455.accept 4 ⟨⟨143360000000,153600000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15470 : p4_15470.accept 4 ⟨⟨143360000000,153600000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15455_15481 : f4_15455_15481.accept 4 ⟨⟨143360000000,153600000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15455 done_p4_15470 (by decide +kernel)
theorem done_p4_15486 : p4_15486.accept 4 ⟨⟨153600000000,163840000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15455_15508 : f4_15455_15508.accept 4 ⟨⟨143360000000,163840000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15455_15481 done_p4_15486 (by decide +kernel)
theorem done_p4_15514 : p4_15514.accept 4 ⟨⟨143360000000,153600000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15537 : p4_15537.accept 4 ⟨⟨153600000000,163840000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15552 : p4_15552.accept 4 ⟨⟨153600000000,163840000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15537_15563 : f4_15537_15563.accept 4 ⟨⟨153600000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15537 done_p4_15552 (by decide +kernel)
theorem done_f4_15514_15563 : f4_15514_15563.accept 4 ⟨⟨143360000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15514 done_f4_15537_15563 (by decide +kernel)
theorem done_f4_15455_15563 : f4_15455_15563.accept 4 ⟨⟨143360000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_15455_15508 done_f4_15514_15563 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
