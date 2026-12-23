import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_3699 : p4_3699.accept 4 ⟨⟨56320000000,58880000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3715 : p4_3715.accept 4 ⟨⟨58880000000,60160000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3730 : p4_3730.accept 4 ⟨⟨60160000000,61440000000⟩,⟨102400000000,103680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3745 : p4_3745.accept 4 ⟨⟨60160000000,61440000000⟩,⟨103680000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3730_3756 : f4_3730_3756.accept 4 ⟨⟨60160000000,61440000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3730 done_p4_3745 (by decide +kernel)
theorem done_f4_3715_3756 : f4_3715_3756.accept 4 ⟨⟨58880000000,61440000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3715 done_f4_3730_3756 (by decide +kernel)
theorem done_p4_3760 : p4_3760.accept 4 ⟨⟨58880000000,60160000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3769 : p4_3769.accept 4 ⟨⟨60160000000,61440000000⟩,⟨104960000000,106240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3782 : p4_3782.accept 4 ⟨⟨60160000000,61440000000⟩,⟨106240000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3769_3793 : f4_3769_3793.accept 4 ⟨⟨60160000000,61440000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3769 done_p4_3782 (by decide +kernel)
theorem done_f4_3760_3793 : f4_3760_3793.accept 4 ⟨⟨58880000000,61440000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3760 done_f4_3769_3793 (by decide +kernel)
theorem done_f4_3715_3793 : f4_3715_3793.accept 4 ⟨⟨58880000000,61440000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_3715_3756 done_f4_3760_3793 (by decide +kernel)
theorem done_f4_3699_3793 : f4_3699_3793.accept 4 ⟨⟨56320000000,61440000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3699 done_f4_3715_3793 (by decide +kernel)
theorem done_p4_3798 : p4_3798.accept 4 ⟨⟨56320000000,58880000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3818 : p4_3818.accept 4 ⟨⟨58880000000,61440000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3833 : p4_3833.accept 4 ⟨⟨58880000000,61440000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3818_3844 : f4_3818_3844.accept 4 ⟨⟨58880000000,61440000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3818 done_p4_3833 (by decide +kernel)
theorem done_f4_3798_3844 : f4_3798_3844.accept 4 ⟨⟨56320000000,61440000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3798 done_f4_3818_3844 (by decide +kernel)
theorem done_f4_3699_3844 : f4_3699_3844.accept 4 ⟨⟨56320000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_3699_3793 done_f4_3798_3844 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
