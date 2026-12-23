import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_7495 : p0_7495.accept 0 ⟨⟨40960000000,51200000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7512 : p0_7512.accept 0 ⟨⟨40960000000,51200000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7495_7525 : f0_7495_7525.accept 0 ⟨⟨40960000000,51200000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7495 done_p0_7512 (by decide +kernel)
theorem done_p0_7530 : p0_7530.accept 0 ⟨⟨51200000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7545 : p0_7545.accept 0 ⟨⟨51200000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7530_7554 : f0_7530_7554.accept 0 ⟨⟨51200000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7530 done_p0_7545 (by decide +kernel)
theorem done_f0_7495_7554 : f0_7495_7554.accept 0 ⟨⟨40960000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7495_7525 done_f0_7530_7554 (by decide +kernel)
theorem done_p0_7560 : p0_7560.accept 0 ⟨⟨40960000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7575 : p0_7575.accept 0 ⟨⟨40960000000,51200000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7560_7586 : f0_7560_7586.accept 0 ⟨⟨40960000000,51200000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7560 done_p0_7575 (by decide +kernel)
theorem done_p0_7591 : p0_7591.accept 0 ⟨⟨51200000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7560_7603 : f0_7560_7603.accept 0 ⟨⟨40960000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7560_7586 done_p0_7591 (by decide +kernel)
theorem done_f0_7495_7603 : f0_7495_7603.accept 0 ⟨⟨40960000000,61440000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7495_7554 done_f0_7560_7603 (by decide +kernel)
theorem done_p0_7610 : p0_7610.accept 0 ⟨⟨61440000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7625 : p0_7625.accept 0 ⟨⟨61440000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7610_7634 : f0_7610_7634.accept 0 ⟨⟨61440000000,71680000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7610 done_p0_7625 (by decide +kernel)
theorem done_p0_7637 : p0_7637.accept 0 ⟨⟨71680000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7610_7649 : f0_7610_7649.accept 0 ⟨⟨61440000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7610_7634 done_p0_7637 (by decide +kernel)
theorem done_p0_7654 : p0_7654.accept 0 ⟨⟨61440000000,71680000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7672 : p0_7672.accept 0 ⟨⟨71680000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7654_7678 : f0_7654_7678.accept 0 ⟨⟨61440000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7654 done_p0_7672 (by decide +kernel)
theorem done_f0_7610_7678 : f0_7610_7678.accept 0 ⟨⟨61440000000,81920000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7610_7649 done_f0_7654_7678 (by decide +kernel)
theorem done_f0_7495_7678 : f0_7495_7678.accept 0 ⟨⟨40960000000,81920000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7495_7603 done_f0_7610_7678 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
