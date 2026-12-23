import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_3851 : p4_3851.accept 4 ⟨⟨51200000000,56320000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3871 : p4_3871.accept 4 ⟨⟨51200000000,56320000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3851_3886 : f4_3851_3886.accept 4 ⟨⟨51200000000,56320000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3851 done_p4_3871 (by decide +kernel)
theorem done_p4_3892 : p4_3892.accept 4 ⟨⟨56320000000,58880000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3906 : p4_3906.accept 4 ⟨⟨56320000000,58880000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3892_3917 : f4_3892_3917.accept 4 ⟨⟨56320000000,58880000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3892 done_p4_3906 (by decide +kernel)
theorem done_p4_3922 : p4_3922.accept 4 ⟨⟨58880000000,61440000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3937 : p4_3937.accept 4 ⟨⟨58880000000,61440000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3922_3948 : f4_3922_3948.accept 4 ⟨⟨58880000000,61440000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3922 done_p4_3937 (by decide +kernel)
theorem done_f4_3892_3948 : f4_3892_3948.accept 4 ⟨⟨56320000000,61440000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_3892_3917 done_f4_3922_3948 (by decide +kernel)
theorem done_p4_3954 : p4_3954.accept 4 ⟨⟨56320000000,58880000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3969 : p4_3969.accept 4 ⟨⟨56320000000,58880000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3954_3978 : f4_3954_3978.accept 4 ⟨⟨56320000000,58880000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3954 done_p4_3969 (by decide +kernel)
theorem done_p4_3983 : p4_3983.accept 4 ⟨⟨58880000000,61440000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3998 : p4_3998.accept 4 ⟨⟨58880000000,61440000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3983_4009 : f4_3983_4009.accept 4 ⟨⟨58880000000,61440000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3983 done_p4_3998 (by decide +kernel)
theorem done_f4_3954_4009 : f4_3954_4009.accept 4 ⟨⟨56320000000,61440000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_3954_3978 done_f4_3983_4009 (by decide +kernel)
theorem done_f4_3892_4009 : f4_3892_4009.accept 4 ⟨⟨56320000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_3892_3948 done_f4_3954_4009 (by decide +kernel)
theorem done_f4_3851_4009 : f4_3851_4009.accept 4 ⟨⟨51200000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_3851_3886 done_f4_3892_4009 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
