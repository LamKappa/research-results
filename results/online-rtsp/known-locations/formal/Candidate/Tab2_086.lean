import Candidate.Sheet2_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_9842 : p2_9842.accept 2 ⟨⟨102400000000,112640000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9868 : p2_9868.accept 2 ⟨⟨112640000000,122880000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9842_9888 : f2_9842_9888.accept 2 ⟨⟨102400000000,122880000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9842 done_p2_9868 (by decide +kernel)
theorem done_p2_9893 : p2_9893.accept 2 ⟨⟨102400000000,112640000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9910 : p2_9910.accept 2 ⟨⟨112640000000,122880000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9893_9923 : f2_9893_9923.accept 2 ⟨⟨102400000000,122880000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9893 done_p2_9910 (by decide +kernel)
theorem done_f2_9842_9923 : f2_9842_9923.accept 2 ⟨⟨102400000000,122880000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9842_9888 done_f2_9893_9923 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
