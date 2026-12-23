import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_8448 : p3_8448.accept 3 ⟨⟨71680000000,76800000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8461 : p3_8461.accept 3 ⟨⟨71680000000,76800000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8448_8482 : f3_8448_8482.accept 3 ⟨⟨71680000000,76800000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8448 done_p3_8461 (by decide +kernel)
theorem done_p3_8486 : p3_8486.accept 3 ⟨⟨76800000000,81920000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8498 : p3_8498.accept 3 ⟨⟨76800000000,81920000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8486_8517 : f3_8486_8517.accept 3 ⟨⟨76800000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8486 done_p3_8498 (by decide +kernel)
theorem done_f3_8448_8517 : f3_8448_8517.accept 3 ⟨⟨71680000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8448_8482 done_f3_8486_8517 (by decide +kernel)
theorem done_p3_8525 : p3_8525.accept 3 ⟨⟨71680000000,74240000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8542 : p3_8542.accept 3 ⟨⟨74240000000,76800000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8525_8550 : f3_8525_8550.accept 3 ⟨⟨71680000000,76800000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8525 done_p3_8542 (by decide +kernel)
theorem done_p3_8556 : p3_8556.accept 3 ⟨⟨71680000000,76800000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8525_8565 : f3_8525_8565.accept 3 ⟨⟨71680000000,76800000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8525_8550 done_p3_8556 (by decide +kernel)
theorem done_p3_8570 : p3_8570.accept 3 ⟨⟨76800000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8525_8578 : f3_8525_8578.accept 3 ⟨⟨71680000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8525_8565 done_p3_8570 (by decide +kernel)
theorem done_f3_8448_8578 : f3_8448_8578.accept 3 ⟨⟨71680000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8448_8517 done_f3_8525_8578 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
