import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_14453 : p1_14453.accept 1 ⟨⟨81920000000,102400000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14479 : p1_14479.accept 1 ⟨⟨81920000000,102400000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14453_14494 : f1_14453_14494.accept 1 ⟨⟨81920000000,102400000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14453 done_p1_14479 (by decide +kernel)
theorem done_p1_14499 : p1_14499.accept 1 ⟨⟨102400000000,122880000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14514 : p1_14514.accept 1 ⟨⟨102400000000,122880000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14499_14525 : f1_14499_14525.accept 1 ⟨⟨102400000000,122880000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14499 done_p1_14514 (by decide +kernel)
theorem done_f1_14453_14525 : f1_14453_14525.accept 1 ⟨⟨81920000000,122880000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14453_14494 done_f1_14499_14525 (by decide +kernel)
theorem done_p1_14532 : p1_14532.accept 1 ⟨⟨81920000000,102400000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14548 : p1_14548.accept 1 ⟨⟨81920000000,102400000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14532_14559 : f1_14532_14559.accept 1 ⟨⟨81920000000,102400000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14532 done_p1_14548 (by decide +kernel)
theorem done_p1_14564 : p1_14564.accept 1 ⟨⟨102400000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14579 : p1_14579.accept 1 ⟨⟨102400000000,122880000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14564_14590 : f1_14564_14590.accept 1 ⟨⟨102400000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14564 done_p1_14579 (by decide +kernel)
theorem done_f1_14532_14590 : f1_14532_14590.accept 1 ⟨⟨81920000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14532_14559 done_f1_14564_14590 (by decide +kernel)
theorem done_f1_14453_14590 : f1_14453_14590.accept 1 ⟨⟨81920000000,122880000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_14453_14525 done_f1_14532_14590 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
