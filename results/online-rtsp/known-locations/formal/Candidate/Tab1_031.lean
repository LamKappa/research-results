import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_3673 : p1_3673.accept 1 ⟨⟨20480000000,25600000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3695 : p1_3695.accept 1 ⟨⟨20480000000,25600000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3673_3713 : f1_3673_3713.accept 1 ⟨⟨20480000000,25600000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3673 done_p1_3695 (by decide +kernel)
theorem done_p1_3718 : p1_3718.accept 1 ⟨⟨25600000000,28160000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3729 : p1_3729.accept 1 ⟨⟨28160000000,30720000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3718_3747 : f1_3718_3747.accept 1 ⟨⟨25600000000,30720000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3718 done_p1_3729 (by decide +kernel)
theorem done_p1_3751 : p1_3751.accept 1 ⟨⟨25600000000,30720000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3718_3764 : f1_3718_3764.accept 1 ⟨⟨25600000000,30720000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3718_3747 done_p1_3751 (by decide +kernel)
theorem done_f1_3673_3764 : f1_3673_3764.accept 1 ⟨⟨20480000000,30720000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3673_3713 done_f1_3718_3764 (by decide +kernel)
theorem done_p1_3770 : p1_3770.accept 1 ⟨⟨20480000000,25600000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3785 : p1_3785.accept 1 ⟨⟨20480000000,25600000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3770_3796 : f1_3770_3796.accept 1 ⟨⟨20480000000,25600000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3770 done_p1_3785 (by decide +kernel)
theorem done_p1_3801 : p1_3801.accept 1 ⟨⟨25600000000,30720000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3816 : p1_3816.accept 1 ⟨⟨25600000000,30720000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3801_3827 : f1_3801_3827.accept 1 ⟨⟨25600000000,30720000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3801 done_p1_3816 (by decide +kernel)
theorem done_f1_3770_3827 : f1_3770_3827.accept 1 ⟨⟨20480000000,30720000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3770_3796 done_f1_3801_3827 (by decide +kernel)
theorem done_f1_3673_3827 : f1_3673_3827.accept 1 ⟨⟨20480000000,30720000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3673_3764 done_f1_3770_3827 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
