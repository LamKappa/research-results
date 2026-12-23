import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9262 : p1_9262.accept 1 ⟨⟨71680000000,76800000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9289 : p1_9289.accept 1 ⟨⟨71680000000,76800000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9262_9310 : f1_9262_9310.accept 1 ⟨⟨71680000000,76800000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9262 done_p1_9289 (by decide +kernel)
theorem done_p1_9316 : p1_9316.accept 1 ⟨⟨76800000000,79360000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9335 : p1_9335.accept 1 ⟨⟨79360000000,81920000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9316_9346 : f1_9316_9346.accept 1 ⟨⟨76800000000,81920000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9316 done_p1_9335 (by decide +kernel)
theorem done_p1_9351 : p1_9351.accept 1 ⟨⟨76800000000,79360000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9368 : p1_9368.accept 1 ⟨⟨79360000000,81920000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9351_9379 : f1_9351_9379.accept 1 ⟨⟨76800000000,81920000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9351 done_p1_9368 (by decide +kernel)
theorem done_f1_9316_9379 : f1_9316_9379.accept 1 ⟨⟨76800000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9316_9346 done_f1_9351_9379 (by decide +kernel)
theorem done_f1_9262_9379 : f1_9262_9379.accept 1 ⟨⟨71680000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9262_9310 done_f1_9316_9379 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
