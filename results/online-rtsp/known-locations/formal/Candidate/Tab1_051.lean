import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_6032 : p1_6032.accept 1 ⟨⟨40960000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6057 : p1_6057.accept 1 ⟨⟨40960000000,51200000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6072 : p1_6072.accept 1 ⟨⟨51200000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6057_6081 : f1_6057_6081.accept 1 ⟨⟨40960000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6057 done_p1_6072 (by decide +kernel)
theorem done_f1_6032_6081 : f1_6032_6081.accept 1 ⟨⟨40960000000,61440000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6032 done_f1_6057_6081 (by decide +kernel)
theorem done_p1_6086 : p1_6086.accept 1 ⟨⟨61440000000,81920000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6101 : p1_6101.accept 1 ⟨⟨61440000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6086_6116 : f1_6086_6116.accept 1 ⟨⟨61440000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6086 done_p1_6101 (by decide +kernel)
theorem done_f1_6032_6116 : f1_6032_6116.accept 1 ⟨⟨40960000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6032_6081 done_f1_6086_6116 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
