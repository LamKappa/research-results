import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_1498 : p4_1498.accept 4 ⟨⟨40960000000,51200000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1516 : p4_1516.accept 4 ⟨⟨51200000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1498_1522 : f4_1498_1522.accept 4 ⟨⟨40960000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1498 done_p4_1516 (by decide +kernel)
theorem done_p4_1527 : p4_1527.accept 4 ⟨⟨40960000000,51200000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1542 : p4_1542.accept 4 ⟨⟨51200000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1527_1553 : f4_1527_1553.accept 4 ⟨⟨40960000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1527 done_p4_1542 (by decide +kernel)
theorem done_f4_1498_1553 : f4_1498_1553.accept 4 ⟨⟨40960000000,61440000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1498_1522 done_f4_1527_1553 (by decide +kernel)
theorem done_p4_1558 : p4_1558.accept 4 ⟨⟨61440000000,81920000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1573 : p4_1573.accept 4 ⟨⟨61440000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1558_1582 : f4_1558_1582.accept 4 ⟨⟨61440000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1558 done_p4_1573 (by decide +kernel)
theorem done_f4_1498_1582 : f4_1498_1582.accept 4 ⟨⟨40960000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1498_1553 done_f4_1558_1582 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
