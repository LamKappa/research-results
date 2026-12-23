import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_10800 : p0_10800.accept 0 ⟨⟨81920000000,92160000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10827 : p0_10827.accept 0 ⟨⟨92160000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10800_10833 : f0_10800_10833.accept 0 ⟨⟨81920000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10800 done_p0_10827 (by decide +kernel)
theorem done_p0_10837 : p0_10837.accept 0 ⟨⟨81920000000,102400000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10800_10850 : f0_10800_10850.accept 0 ⟨⟨81920000000,102400000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10800_10833 done_p0_10837 (by decide +kernel)
theorem done_p0_10855 : p0_10855.accept 0 ⟨⟨102400000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10878 : p0_10878.accept 0 ⟨⟨102400000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10855_10899 : f0_10855_10899.accept 0 ⟨⟨102400000000,122880000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10855 done_p0_10878 (by decide +kernel)
theorem done_f0_10800_10899 : f0_10800_10899.accept 0 ⟨⟨81920000000,122880000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10800_10850 done_f0_10855_10899 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
