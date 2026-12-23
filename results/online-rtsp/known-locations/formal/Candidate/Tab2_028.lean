import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3279 : p2_3279.accept 2 ⟨⟨61440000000,66560000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3295 : p2_3295.accept 2 ⟨⟨66560000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3279_3315 : f2_3279_3315.accept 2 ⟨⟨61440000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3279 done_p2_3295 (by decide +kernel)
theorem done_p2_3320 : p2_3320.accept 2 ⟨⟨61440000000,66560000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3337 : p2_3337.accept 2 ⟨⟨66560000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3320_3354 : f2_3320_3354.accept 2 ⟨⟨61440000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3320 done_p2_3337 (by decide +kernel)
theorem done_f2_3279_3354 : f2_3279_3354.accept 2 ⟨⟨61440000000,71680000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3279_3315 done_f2_3320_3354 (by decide +kernel)
theorem done_p2_3361 : p2_3361.accept 2 ⟨⟨71680000000,76800000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3383 : p2_3383.accept 2 ⟨⟨76800000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3361_3396 : f2_3361_3396.accept 2 ⟨⟨71680000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3361 done_p2_3383 (by decide +kernel)
theorem done_p2_3402 : p2_3402.accept 2 ⟨⟨71680000000,76800000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3427 : p2_3427.accept 2 ⟨⟨76800000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3402_3441 : f2_3402_3441.accept 2 ⟨⟨71680000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3402 done_p2_3427 (by decide +kernel)
theorem done_f2_3361_3441 : f2_3361_3441.accept 2 ⟨⟨71680000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3361_3396 done_f2_3402_3441 (by decide +kernel)
theorem done_f2_3279_3441 : f2_3279_3441.accept 2 ⟨⟨61440000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3279_3354 done_f2_3361_3441 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
