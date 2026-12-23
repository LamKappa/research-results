import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_14331 : p1_14331.accept 1 ⟨⟨122880000000,143360000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14355 : p1_14355.accept 1 ⟨⟨122880000000,143360000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14331_14372 : f1_14331_14372.accept 1 ⟨⟨122880000000,143360000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14331 done_p1_14355 (by decide +kernel)
theorem done_p1_14377 : p1_14377.accept 1 ⟨⟨143360000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14331_14391 : f1_14331_14391.accept 1 ⟨⟨122880000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14331_14372 done_p1_14377 (by decide +kernel)
theorem done_p1_14397 : p1_14397.accept 1 ⟨⟨122880000000,143360000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14414 : p1_14414.accept 1 ⟨⟨122880000000,143360000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14397_14425 : f1_14397_14425.accept 1 ⟨⟨122880000000,143360000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14397 done_p1_14414 (by decide +kernel)
theorem done_p1_14430 : p1_14430.accept 1 ⟨⟨143360000000,163840000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14397_14444 : f1_14397_14444.accept 1 ⟨⟨122880000000,163840000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14397_14425 done_p1_14430 (by decide +kernel)
theorem done_f1_14331_14444 : f1_14331_14444.accept 1 ⟨⟨122880000000,163840000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_14331_14391 done_f1_14397_14444 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
