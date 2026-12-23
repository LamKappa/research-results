import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9488 : p1_9488.accept 1 ⟨⟨71680000000,76800000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9505 : p1_9505.accept 1 ⟨⟨71680000000,76800000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9488_9516 : f1_9488_9516.accept 1 ⟨⟨71680000000,76800000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9488 done_p1_9505 (by decide +kernel)
theorem done_p1_9521 : p1_9521.accept 1 ⟨⟨76800000000,81920000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9544 : p1_9544.accept 1 ⟨⟨76800000000,81920000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9521_9557 : f1_9521_9557.accept 1 ⟨⟨76800000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9521 done_p1_9544 (by decide +kernel)
theorem done_f1_9488_9557 : f1_9488_9557.accept 1 ⟨⟨71680000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9488_9516 done_f1_9521_9557 (by decide +kernel)
theorem done_p1_9563 : p1_9563.accept 1 ⟨⟨71680000000,76800000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9590 : p1_9590.accept 1 ⟨⟨76800000000,81920000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9605 : p1_9605.accept 1 ⟨⟨76800000000,81920000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9590_9620 : f1_9590_9620.accept 1 ⟨⟨76800000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9590 done_p1_9605 (by decide +kernel)
theorem done_f1_9563_9620 : f1_9563_9620.accept 1 ⟨⟨71680000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9563 done_f1_9590_9620 (by decide +kernel)
theorem done_f1_9488_9620 : f1_9488_9620.accept 1 ⟨⟨71680000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9488_9557 done_f1_9563_9620 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
