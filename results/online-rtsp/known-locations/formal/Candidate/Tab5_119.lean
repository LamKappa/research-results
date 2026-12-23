import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_15291 : p5_15291.accept 5 ⟨⟨76800000000,79360000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15315 : p5_15315.accept 5 ⟨⟨79360000000,81920000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15291_15334 : f5_15291_15334.accept 5 ⟨⟨76800000000,81920000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_15291 done_p5_15315 (by decide +kernel)
theorem done_p5_15340 : p5_15340.accept 5 ⟨⟨76800000000,79360000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15365 : p5_15365.accept 5 ⟨⟨79360000000,81920000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15340_15377 : f5_15340_15377.accept 5 ⟨⟨76800000000,81920000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_15340 done_p5_15365 (by decide +kernel)
theorem done_f5_15291_15377 : f5_15291_15377.accept 5 ⟨⟨76800000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_15291_15334 done_f5_15340_15377 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
