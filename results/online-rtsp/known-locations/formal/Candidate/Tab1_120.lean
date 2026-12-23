import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_14597 : p1_14597.accept 1 ⟨⟨122880000000,143360000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14612 : p1_14612.accept 1 ⟨⟨122880000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14597_14623 : f1_14597_14623.accept 1 ⟨⟨122880000000,143360000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14597 done_p1_14612 (by decide +kernel)
theorem done_p1_14628 : p1_14628.accept 1 ⟨⟨143360000000,163840000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14597_14642 : f1_14597_14642.accept 1 ⟨⟨122880000000,163840000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14597_14623 done_p1_14628 (by decide +kernel)
theorem done_p1_14648 : p1_14648.accept 1 ⟨⟨122880000000,143360000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14673 : p1_14673.accept 1 ⟨⟨143360000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14648_14681 : f1_14648_14681.accept 1 ⟨⟨122880000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_14648 done_p1_14673 (by decide +kernel)
theorem done_f1_14597_14681 : f1_14597_14681.accept 1 ⟨⟨122880000000,163840000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_14597_14642 done_f1_14648_14681 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
