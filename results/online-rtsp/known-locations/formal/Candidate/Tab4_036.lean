import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4608 : p4_4608.accept 4 ⟨⟨61440000000,64000000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4635 : p4_4635.accept 4 ⟨⟨64000000000,65280000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4644 : p4_4644.accept 4 ⟨⟨65280000000,66560000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4635_4662 : f4_4635_4662.accept 4 ⟨⟨64000000000,66560000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4635 done_p4_4644 (by decide +kernel)
theorem done_p4_4666 : p4_4666.accept 4 ⟨⟨64000000000,66560000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4635_4677 : f4_4635_4677.accept 4 ⟨⟨64000000000,66560000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4635_4662 done_p4_4666 (by decide +kernel)
theorem done_f4_4608_4677 : f4_4608_4677.accept 4 ⟨⟨61440000000,66560000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4608 done_f4_4635_4677 (by decide +kernel)
theorem done_p4_4682 : p4_4682.accept 4 ⟨⟨61440000000,64000000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4700 : p4_4700.accept 4 ⟨⟨64000000000,66560000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4715 : p4_4715.accept 4 ⟨⟨64000000000,66560000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4700_4726 : f4_4700_4726.accept 4 ⟨⟨64000000000,66560000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4700 done_p4_4715 (by decide +kernel)
theorem done_f4_4682_4726 : f4_4682_4726.accept 4 ⟨⟨61440000000,66560000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4682 done_f4_4700_4726 (by decide +kernel)
theorem done_f4_4608_4726 : f4_4608_4726.accept 4 ⟨⟨61440000000,66560000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4608_4677 done_f4_4682_4726 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
