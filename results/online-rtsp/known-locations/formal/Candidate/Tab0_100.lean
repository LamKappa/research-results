import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_10343 : p0_10343.accept 0 ⟨⟨102400000000,112640000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10360 : p0_10360.accept 0 ⟨⟨112640000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10343_10373 : f0_10343_10373.accept 0 ⟨⟨102400000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10343 done_p0_10360 (by decide +kernel)
theorem done_p0_10379 : p0_10379.accept 0 ⟨⟨102400000000,112640000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10392 : p0_10392.accept 0 ⟨⟨102400000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10379_10403 : f0_10379_10403.accept 0 ⟨⟨102400000000,112640000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10379 done_p0_10392 (by decide +kernel)
theorem done_p0_10407 : p0_10407.accept 0 ⟨⟨112640000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10379_10426 : f0_10379_10426.accept 0 ⟨⟨102400000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10379_10403 done_p0_10407 (by decide +kernel)
theorem done_f0_10343_10426 : f0_10343_10426.accept 0 ⟨⟨102400000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10343_10373 done_f0_10379_10426 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
