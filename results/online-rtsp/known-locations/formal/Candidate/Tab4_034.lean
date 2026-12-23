import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4360 : p4_4360.accept 4 ⟨⟨61440000000,62720000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4377 : p4_4377.accept 4 ⟨⟨62720000000,64000000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4360_4397 : f4_4360_4397.accept 4 ⟨⟨61440000000,64000000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4360 done_p4_4377 (by decide +kernel)
theorem done_p4_4401 : p4_4401.accept 4 ⟨⟨61440000000,64000000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4360_4412 : f4_4360_4412.accept 4 ⟨⟨61440000000,64000000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4360_4397 done_p4_4401 (by decide +kernel)
theorem done_p4_4419 : p4_4419.accept 4 ⟨⟨64000000000,65280000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4443 : p4_4443.accept 4 ⟨⟨65280000000,66560000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4419_4456 : f4_4419_4456.accept 4 ⟨⟨64000000000,66560000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4419 done_p4_4443 (by decide +kernel)
theorem done_p4_4462 : p4_4462.accept 4 ⟨⟨64000000000,65280000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4477 : p4_4477.accept 4 ⟨⟨65280000000,66560000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4462_4499 : f4_4462_4499.accept 4 ⟨⟨64000000000,66560000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4462 done_p4_4477 (by decide +kernel)
theorem done_f4_4419_4499 : f4_4419_4499.accept 4 ⟨⟨64000000000,66560000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4419_4456 done_f4_4462_4499 (by decide +kernel)
theorem done_f4_4360_4499 : f4_4360_4499.accept 4 ⟨⟨61440000000,66560000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4360_4412 done_f4_4419_4499 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
