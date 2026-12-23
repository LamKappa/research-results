import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5444 : p2_5444.accept 2 ⟨⟨81920000000,92160000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5457 : p2_5457.accept 2 ⟨⟨81920000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5444_5474 : f2_5444_5474.accept 2 ⟨⟨81920000000,92160000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5444 done_p2_5457 (by decide +kernel)
theorem done_p2_5478 : p2_5478.accept 2 ⟨⟨92160000000,102400000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5486 : p2_5486.accept 2 ⟨⟨92160000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5478_5509 : f2_5478_5509.accept 2 ⟨⟨92160000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5478 done_p2_5486 (by decide +kernel)
theorem done_f2_5444_5509 : f2_5444_5509.accept 2 ⟨⟨81920000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5444_5474 done_f2_5478_5509 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
