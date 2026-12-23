import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8171 : p2_8171.accept 2 ⟨⟨143360000000,163840000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8188 : p2_8188.accept 2 ⟨⟨143360000000,153600000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8213 : p2_8213.accept 2 ⟨⟨153600000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8188_8213 : f2_8188_8213.accept 2 ⟨⟨143360000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8188 done_p2_8213 (by decide +kernel)
theorem done_f2_8171_8213 : f2_8171_8213.accept 2 ⟨⟨143360000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8171 done_f2_8188_8213 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
