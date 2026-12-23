import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_6520 : p1_6520.accept 1 ⟨⟨40960000000,43520000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6530 : p1_6530.accept 1 ⟨⟨43520000000,46080000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6520_6545 : f1_6520_6545.accept 1 ⟨⟨40960000000,46080000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6520 done_p1_6530 (by decide +kernel)
theorem done_p1_6550 : p1_6550.accept 1 ⟨⟨40960000000,43520000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6568 : p1_6568.accept 1 ⟨⟨43520000000,46080000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6550_6574 : f1_6550_6574.accept 1 ⟨⟨40960000000,46080000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6550 done_p1_6568 (by decide +kernel)
theorem done_f1_6520_6574 : f1_6520_6574.accept 1 ⟨⟨40960000000,46080000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6520_6545 done_f1_6550_6574 (by decide +kernel)
theorem done_p1_6581 : p1_6581.accept 1 ⟨⟨46080000000,48640000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6596 : p1_6596.accept 1 ⟨⟨46080000000,48640000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6581_6607 : f1_6581_6607.accept 1 ⟨⟨46080000000,48640000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6581 done_p1_6596 (by decide +kernel)
theorem done_p1_6613 : p1_6613.accept 1 ⟨⟨48640000000,51200000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6629 : p1_6629.accept 1 ⟨⟨48640000000,51200000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6613_6640 : f1_6613_6640.accept 1 ⟨⟨48640000000,51200000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6613 done_p1_6629 (by decide +kernel)
theorem done_f1_6581_6640 : f1_6581_6640.accept 1 ⟨⟨46080000000,51200000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6581_6607 done_f1_6613_6640 (by decide +kernel)
theorem done_p1_6645 : p1_6645.accept 1 ⟨⟨46080000000,48640000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6665 : p1_6665.accept 1 ⟨⟨48640000000,51200000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6680 : p1_6680.accept 1 ⟨⟨48640000000,51200000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6665_6689 : f1_6665_6689.accept 1 ⟨⟨48640000000,51200000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6665 done_p1_6680 (by decide +kernel)
theorem done_f1_6645_6689 : f1_6645_6689.accept 1 ⟨⟨46080000000,51200000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6645 done_f1_6665_6689 (by decide +kernel)
theorem done_f1_6581_6689 : f1_6581_6689.accept 1 ⟨⟨46080000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6581_6640 done_f1_6645_6689 (by decide +kernel)
theorem done_f1_6520_6689 : f1_6520_6689.accept 1 ⟨⟨40960000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6520_6574 done_f1_6581_6689 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
