import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_2762 : p3_2762.accept 3 ⟨⟨20480000000,25600000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2783 : p3_2783.accept 3 ⟨⟨20480000000,25600000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2762_2796 : f3_2762_2796.accept 3 ⟨⟨20480000000,25600000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2762 done_p3_2783 (by decide +kernel)
theorem done_p3_2802 : p3_2802.accept 3 ⟨⟨25600000000,28160000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2822 : p3_2822.accept 3 ⟨⟨28160000000,30720000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2802_2834 : f3_2802_2834.accept 3 ⟨⟨25600000000,30720000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2802 done_p3_2822 (by decide +kernel)
theorem done_p3_2838 : p3_2838.accept 3 ⟨⟨25600000000,30720000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2802_2861 : f3_2802_2861.accept 3 ⟨⟨25600000000,30720000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2802_2834 done_p3_2838 (by decide +kernel)
theorem done_f3_2762_2861 : f3_2762_2861.accept 3 ⟨⟨20480000000,30720000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2762_2796 done_f3_2802_2861 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
