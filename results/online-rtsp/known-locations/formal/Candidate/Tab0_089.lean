import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9333 : p0_9333.accept 0 ⟨⟨161280000000,161920000000⟩,⟨2560000000,3200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9336 : p0_9336.accept 0 ⟨⟨161920000000,162560000000⟩,⟨2560000000,2880000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9357 : p0_9357.accept 0 ⟨⟨161920000000,162240000000⟩,⟨2880000000,3200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9362 : p0_9362.accept 0 ⟨⟨162240000000,162560000000⟩,⟨2880000000,3040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9381 : p0_9381.accept 0 ⟨⟨162240000000,162560000000⟩,⟨3040000000,3200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9362_9390 : f0_9362_9390.accept 0 ⟨⟨162240000000,162560000000⟩,⟨2880000000,3200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9362 done_p0_9381 (by decide +kernel)
theorem done_f0_9357_9390 : f0_9357_9390.accept 0 ⟨⟨161920000000,162560000000⟩,⟨2880000000,3200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9357 done_f0_9362_9390 (by decide +kernel)
theorem done_f0_9336_9390 : f0_9336_9390.accept 0 ⟨⟨161920000000,162560000000⟩,⟨2560000000,3200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9336 done_f0_9357_9390 (by decide +kernel)
theorem done_f0_9333_9390 : f0_9333_9390.accept 0 ⟨⟨161280000000,162560000000⟩,⟨2560000000,3200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9333 done_f0_9336_9390 (by decide +kernel)
theorem done_p0_9392 : p0_9392.accept 0 ⟨⟨161280000000,161920000000⟩,⟨3200000000,3840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9397 : p0_9397.accept 0 ⟨⟨161920000000,162560000000⟩,⟨3200000000,3520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9419 : p0_9419.accept 0 ⟨⟨161920000000,162240000000⟩,⟨3520000000,3840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9443 : p0_9443.accept 0 ⟨⟨162240000000,162560000000⟩,⟨3520000000,3840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9419_9443 : f0_9419_9443.accept 0 ⟨⟨161920000000,162560000000⟩,⟨3520000000,3840000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9419 done_p0_9443 (by decide +kernel)
theorem done_f0_9397_9443 : f0_9397_9443.accept 0 ⟨⟨161920000000,162560000000⟩,⟨3200000000,3840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9397 done_f0_9419_9443 (by decide +kernel)
theorem done_f0_9392_9443 : f0_9392_9443.accept 0 ⟨⟨161280000000,162560000000⟩,⟨3200000000,3840000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9392 done_f0_9397_9443 (by decide +kernel)
theorem done_f0_9333_9443 : f0_9333_9443.accept 0 ⟨⟨161280000000,162560000000⟩,⟨2560000000,3840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9333_9390 done_f0_9392_9443 (by decide +kernel)
theorem done_p0_9444 : p0_9444.accept 0 ⟨⟨162560000000,163840000000⟩,⟨2560000000,3840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9333_9444 : f0_9333_9444.accept 0 ⟨⟨161280000000,163840000000⟩,⟨2560000000,3840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9333_9443 done_p0_9444 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
