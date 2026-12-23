import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_8526 : p1_8526.accept 1 ⟨⟨51200000000,56320000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8552 : p1_8552.accept 1 ⟨⟨51200000000,56320000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8526_8565 : f1_8526_8565.accept 1 ⟨⟨51200000000,56320000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8526 done_p1_8552 (by decide +kernel)
theorem done_p1_8571 : p1_8571.accept 1 ⟨⟨56320000000,58880000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8590 : p1_8590.accept 1 ⟨⟨58880000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8571_8605 : f1_8571_8605.accept 1 ⟨⟨56320000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8571 done_p1_8590 (by decide +kernel)
theorem done_p1_8609 : p1_8609.accept 1 ⟨⟨56320000000,61440000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8571_8624 : f1_8571_8624.accept 1 ⟨⟨56320000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8571_8605 done_p1_8609 (by decide +kernel)
theorem done_f1_8526_8624 : f1_8526_8624.accept 1 ⟨⟨51200000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8526_8565 done_f1_8571_8624 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
