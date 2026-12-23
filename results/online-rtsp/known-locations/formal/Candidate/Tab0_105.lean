import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_10908 : p0_10908.accept 0 ⟨⟨122880000000,133120000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10923 : p0_10923.accept 0 ⟨⟨133120000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10908_10931 : f0_10908_10931.accept 0 ⟨⟨122880000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10908 done_p0_10923 (by decide +kernel)
theorem done_p0_10936 : p0_10936.accept 0 ⟨⟨122880000000,133120000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10946 : p0_10946.accept 0 ⟨⟨133120000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10936_10966 : f0_10936_10966.accept 0 ⟨⟨122880000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10936 done_p0_10946 (by decide +kernel)
theorem done_f0_10908_10966 : f0_10908_10966.accept 0 ⟨⟨122880000000,143360000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10908_10931 done_f0_10936_10966 (by decide +kernel)
theorem done_p0_10971 : p0_10971.accept 0 ⟨⟨143360000000,163840000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10985 : p0_10985.accept 0 ⟨⟨143360000000,163840000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10971_11007 : f0_10971_11007.accept 0 ⟨⟨143360000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10971 done_p0_10985 (by decide +kernel)
theorem done_f0_10908_11007 : f0_10908_11007.accept 0 ⟨⟨122880000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10908_10966 done_f0_10971_11007 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
