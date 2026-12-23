import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_11298 : p0_11298.accept 0 ⟨⟨122880000000,143360000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11313 : p0_11313.accept 0 ⟨⟨122880000000,143360000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11298_11324 : f0_11298_11324.accept 0 ⟨⟨122880000000,143360000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_11298 done_p0_11313 (by decide +kernel)
theorem done_p0_11329 : p0_11329.accept 0 ⟨⟨143360000000,153600000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11338 : p0_11338.accept 0 ⟨⟨153600000000,163840000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11329_11358 : f0_11329_11358.accept 0 ⟨⟨143360000000,163840000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_11329 done_p0_11338 (by decide +kernel)
theorem done_p0_11362 : p0_11362.accept 0 ⟨⟨143360000000,163840000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11329_11377 : f0_11329_11377.accept 0 ⟨⟨143360000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_11329_11358 done_p0_11362 (by decide +kernel)
theorem done_f0_11298_11377 : f0_11298_11377.accept 0 ⟨⟨122880000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_11298_11324 done_f0_11329_11377 (by decide +kernel)
theorem done_p0_11382 : p0_11382.accept 0 ⟨⟨122880000000,143360000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11400 : p0_11400.accept 0 ⟨⟨143360000000,163840000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11382_11422 : f0_11382_11422.accept 0 ⟨⟨122880000000,163840000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_11382 done_p0_11400 (by decide +kernel)
theorem done_f0_11298_11422 : f0_11298_11422.accept 0 ⟨⟨122880000000,163840000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_11298_11377 done_f0_11382_11422 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
