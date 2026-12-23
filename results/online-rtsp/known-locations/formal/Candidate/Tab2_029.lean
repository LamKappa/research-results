import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3448 : p2_3448.accept 2 ⟨⟨61440000000,66560000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3467 : p2_3467.accept 2 ⟨⟨66560000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3448_3482 : f2_3448_3482.accept 2 ⟨⟨61440000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3448 done_p2_3467 (by decide +kernel)
theorem done_p2_3487 : p2_3487.accept 2 ⟨⟨61440000000,71680000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3448_3509 : f2_3448_3509.accept 2 ⟨⟨61440000000,71680000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3448_3482 done_p2_3487 (by decide +kernel)
theorem done_p2_3514 : p2_3514.accept 2 ⟨⟨71680000000,81920000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3531 : p2_3531.accept 2 ⟨⟨71680000000,81920000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3514_3542 : f2_3514_3542.accept 2 ⟨⟨71680000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3514 done_p2_3531 (by decide +kernel)
theorem done_f2_3448_3542 : f2_3448_3542.accept 2 ⟨⟨61440000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3448_3509 done_f2_3514_3542 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
