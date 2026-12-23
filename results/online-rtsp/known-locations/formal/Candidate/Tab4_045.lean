import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_5730 : p4_5730.accept 4 ⟨⟨40960000000,46080000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5753 : p4_5753.accept 4 ⟨⟨40960000000,43520000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5761 : p4_5761.accept 4 ⟨⟨43520000000,46080000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5753_5778 : f4_5753_5778.accept 4 ⟨⟨40960000000,46080000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5753 done_p4_5761 (by decide +kernel)
theorem done_f4_5730_5778 : f4_5730_5778.accept 4 ⟨⟨40960000000,46080000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5730 done_f4_5753_5778 (by decide +kernel)
theorem done_p4_5784 : p4_5784.accept 4 ⟨⟨46080000000,48640000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5797 : p4_5797.accept 4 ⟨⟨48640000000,51200000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5784_5808 : f4_5784_5808.accept 4 ⟨⟨46080000000,51200000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5784 done_p4_5797 (by decide +kernel)
theorem done_p4_5813 : p4_5813.accept 4 ⟨⟨46080000000,48640000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5828 : p4_5828.accept 4 ⟨⟨48640000000,51200000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5813_5845 : f4_5813_5845.accept 4 ⟨⟨46080000000,51200000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5813 done_p4_5828 (by decide +kernel)
theorem done_f4_5784_5845 : f4_5784_5845.accept 4 ⟨⟨46080000000,51200000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_5784_5808 done_f4_5813_5845 (by decide +kernel)
theorem done_f4_5730_5845 : f4_5730_5845.accept 4 ⟨⟨40960000000,51200000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5730_5778 done_f4_5784_5845 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
