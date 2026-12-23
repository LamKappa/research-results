import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_13379 : p5_13379.accept 5 ⟨⟨71680000000,74240000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13394 : p5_13394.accept 5 ⟨⟨71680000000,74240000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13379_13405 : f5_13379_13405.accept 5 ⟨⟨71680000000,74240000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13379 done_p5_13394 (by decide +kernel)
theorem done_p5_13410 : p5_13410.accept 5 ⟨⟨74240000000,76800000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13425 : p5_13425.accept 5 ⟨⟨74240000000,76800000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13410_13436 : f5_13410_13436.accept 5 ⟨⟨74240000000,76800000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13410 done_p5_13425 (by decide +kernel)
theorem done_f5_13379_13436 : f5_13379_13436.accept 5 ⟨⟨71680000000,76800000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13379_13405 done_f5_13410_13436 (by decide +kernel)
theorem done_p5_13442 : p5_13442.accept 5 ⟨⟨71680000000,74240000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13457 : p5_13457.accept 5 ⟨⟨71680000000,74240000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13442_13468 : f5_13442_13468.accept 5 ⟨⟨71680000000,74240000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13442 done_p5_13457 (by decide +kernel)
theorem done_p5_13473 : p5_13473.accept 5 ⟨⟨74240000000,76800000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13488 : p5_13488.accept 5 ⟨⟨74240000000,76800000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13473_13499 : f5_13473_13499.accept 5 ⟨⟨74240000000,76800000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13473 done_p5_13488 (by decide +kernel)
theorem done_f5_13442_13499 : f5_13442_13499.accept 5 ⟨⟨71680000000,76800000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13442_13468 done_f5_13473_13499 (by decide +kernel)
theorem done_f5_13379_13499 : f5_13379_13499.accept 5 ⟨⟨71680000000,76800000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_13379_13436 done_f5_13442_13499 (by decide +kernel)
theorem done_p5_13505 : p5_13505.accept 5 ⟨⟨76800000000,81920000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13528 : p5_13528.accept 5 ⟨⟨76800000000,81920000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13505_13544 : f5_13505_13544.accept 5 ⟨⟨76800000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13505 done_p5_13528 (by decide +kernel)
theorem done_f5_13379_13544 : f5_13379_13544.accept 5 ⟨⟨71680000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13379_13499 done_f5_13505_13544 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
