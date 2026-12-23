import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_25394 : p5_25394.accept 5 ⟨⟨81920000000,92160000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25416 : p5_25416.accept 5 ⟨⟨81920000000,92160000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25394_25423 : f5_25394_25423.accept 5 ⟨⟨81920000000,92160000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25394 done_p5_25416 (by decide +kernel)
theorem done_p5_25429 : p5_25429.accept 5 ⟨⟨92160000000,102400000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25448 : p5_25448.accept 5 ⟨⟨92160000000,102400000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25429_25452 : f5_25429_25452.accept 5 ⟨⟨92160000000,102400000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25429 done_p5_25448 (by decide +kernel)
theorem done_f5_25394_25452 : f5_25394_25452.accept 5 ⟨⟨81920000000,102400000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25394_25423 done_f5_25429_25452 (by decide +kernel)
theorem done_p5_25457 : p5_25457.accept 5 ⟨⟨81920000000,102400000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25394_25471 : f5_25394_25471.accept 5 ⟨⟨81920000000,102400000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25394_25452 done_p5_25457 (by decide +kernel)
theorem done_p5_25478 : p5_25478.accept 5 ⟨⟨102400000000,112640000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25505 : p5_25505.accept 5 ⟨⟨112640000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25478_25527 : f5_25478_25527.accept 5 ⟨⟨102400000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_25478 done_p5_25505 (by decide +kernel)
theorem done_p5_25531 : p5_25531.accept 5 ⟨⟨102400000000,122880000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25478_25542 : f5_25478_25542.accept 5 ⟨⟨102400000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25478_25527 done_p5_25531 (by decide +kernel)
theorem done_f5_25394_25542 : f5_25394_25542.accept 5 ⟨⟨81920000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25394_25471 done_f5_25478_25542 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
