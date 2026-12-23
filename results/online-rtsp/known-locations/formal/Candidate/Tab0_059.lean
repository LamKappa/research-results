import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_7114 : p0_7114.accept 0 ⟨⟨61440000000,66560000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7128 : p0_7128.accept 0 ⟨⟨66560000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7114_7146 : f0_7114_7146.accept 0 ⟨⟨61440000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7114 done_p0_7128 (by decide +kernel)
theorem done_p0_7150 : p0_7150.accept 0 ⟨⟨61440000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7114_7173 : f0_7114_7173.accept 0 ⟨⟨61440000000,71680000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7114_7146 done_p0_7150 (by decide +kernel)
theorem done_p0_7179 : p0_7179.accept 0 ⟨⟨71680000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7200 : p0_7200.accept 0 ⟨⟨71680000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7179_7220 : f0_7179_7220.accept 0 ⟨⟨71680000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7179 done_p0_7200 (by decide +kernel)
theorem done_f0_7114_7220 : f0_7114_7220.accept 0 ⟨⟨61440000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7114_7173 done_f0_7179_7220 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
