import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_11430 : p0_11430.accept 0 ⟨⟨81920000000,102400000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11445 : p0_11445.accept 0 ⟨⟨81920000000,102400000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11430_11456 : f0_11430_11456.accept 0 ⟨⟨81920000000,102400000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_11430 done_p0_11445 (by decide +kernel)
theorem done_p0_11461 : p0_11461.accept 0 ⟨⟨102400000000,122880000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11430_11467 : f0_11430_11467.accept 0 ⟨⟨81920000000,122880000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_11430_11456 done_p0_11461 (by decide +kernel)
theorem done_p0_11472 : p0_11472.accept 0 ⟨⟨81920000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11430_11492 : f0_11430_11492.accept 0 ⟨⟨81920000000,122880000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_11430_11467 done_p0_11472 (by decide +kernel)
theorem done_p0_11497 : p0_11497.accept 0 ⟨⟨122880000000,143360000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11504 : p0_11504.accept 0 ⟨⟨143360000000,163840000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11497_11524 : f0_11497_11524.accept 0 ⟨⟨122880000000,163840000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_11497 done_p0_11504 (by decide +kernel)
theorem done_p0_11528 : p0_11528.accept 0 ⟨⟨122880000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11497_11541 : f0_11497_11541.accept 0 ⟨⟨122880000000,163840000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_11497_11524 done_p0_11528 (by decide +kernel)
theorem done_f0_11430_11541 : f0_11430_11541.accept 0 ⟨⟨81920000000,163840000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_11430_11492 done_f0_11497_11541 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
