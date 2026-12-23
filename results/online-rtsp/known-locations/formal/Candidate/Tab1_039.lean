import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4567 : p1_4567.accept 1 ⟨⟨20480000000,25600000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4582 : p1_4582.accept 1 ⟨⟨20480000000,25600000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4567_4593 : f1_4567_4593.accept 1 ⟨⟨20480000000,25600000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4567 done_p1_4582 (by decide +kernel)
theorem done_p1_4598 : p1_4598.accept 1 ⟨⟨25600000000,30720000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4613 : p1_4613.accept 1 ⟨⟨25600000000,30720000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4598_4624 : f1_4598_4624.accept 1 ⟨⟨25600000000,30720000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4598 done_p1_4613 (by decide +kernel)
theorem done_f1_4567_4624 : f1_4567_4624.accept 1 ⟨⟨20480000000,30720000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4567_4593 done_f1_4598_4624 (by decide +kernel)
theorem done_p1_4630 : p1_4630.accept 1 ⟨⟨20480000000,25600000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4645 : p1_4645.accept 1 ⟨⟨20480000000,25600000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4630_4656 : f1_4630_4656.accept 1 ⟨⟨20480000000,25600000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4630 done_p1_4645 (by decide +kernel)
theorem done_p1_4661 : p1_4661.accept 1 ⟨⟨25600000000,30720000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4676 : p1_4676.accept 1 ⟨⟨25600000000,30720000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4661_4687 : f1_4661_4687.accept 1 ⟨⟨25600000000,30720000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4661 done_p1_4676 (by decide +kernel)
theorem done_f1_4630_4687 : f1_4630_4687.accept 1 ⟨⟨20480000000,30720000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4630_4656 done_f1_4661_4687 (by decide +kernel)
theorem done_f1_4567_4687 : f1_4567_4687.accept 1 ⟨⟨20480000000,30720000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4567_4624 done_f1_4630_4687 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
