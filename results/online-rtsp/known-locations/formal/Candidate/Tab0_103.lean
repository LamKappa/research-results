import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_10690 : p0_10690.accept 0 ⟨⟨102400000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10705 : p0_10705.accept 0 ⟨⟨102400000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10690_10716 : f0_10690_10716.accept 0 ⟨⟨102400000000,112640000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10690 done_p0_10705 (by decide +kernel)
theorem done_p0_10721 : p0_10721.accept 0 ⟨⟨112640000000,122880000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10748 : p0_10748.accept 0 ⟨⟨112640000000,122880000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10721_10761 : f0_10721_10761.accept 0 ⟨⟨112640000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10721 done_p0_10748 (by decide +kernel)
theorem done_f0_10690_10761 : f0_10690_10761.accept 0 ⟨⟨102400000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10690_10716 done_f0_10721_10761 (by decide +kernel)
theorem done_p0_10766 : p0_10766.accept 0 ⟨⟨102400000000,112640000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10785 : p0_10785.accept 0 ⟨⟨112640000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10766_10792 : f0_10766_10792.accept 0 ⟨⟨102400000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10766 done_p0_10785 (by decide +kernel)
theorem done_f0_10690_10792 : f0_10690_10792.accept 0 ⟨⟨102400000000,122880000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10690_10761 done_f0_10766_10792 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
