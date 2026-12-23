import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_18570 : p4_18570.accept 4 ⟨⟨112640000000,115200000000⟩,⟨194560000000,197120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18585 : p4_18585.accept 4 ⟨⟨112640000000,115200000000⟩,⟨197120000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18570_18599 : f4_18570_18599.accept 4 ⟨⟨112640000000,115200000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18570 done_p4_18585 (by decide +kernel)
theorem done_p4_18606 : p4_18606.accept 4 ⟨⟨115200000000,116480000000⟩,⟨194560000000,197120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18628 : p4_18628.accept 4 ⟨⟨116480000000,117760000000⟩,⟨194560000000,197120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18606_18639 : f4_18606_18639.accept 4 ⟨⟨115200000000,117760000000⟩,⟨194560000000,197120000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18606 done_p4_18628 (by decide +kernel)
theorem done_p4_18643 : p4_18643.accept 4 ⟨⟨115200000000,116480000000⟩,⟨197120000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18652 : p4_18652.accept 4 ⟨⟨116480000000,117760000000⟩,⟨197120000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18643_18672 : f4_18643_18672.accept 4 ⟨⟨115200000000,117760000000⟩,⟨197120000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18643 done_p4_18652 (by decide +kernel)
theorem done_f4_18606_18672 : f4_18606_18672.accept 4 ⟨⟨115200000000,117760000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18606_18639 done_f4_18643_18672 (by decide +kernel)
theorem done_f4_18570_18672 : f4_18570_18672.accept 4 ⟨⟨112640000000,117760000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18570_18599 done_f4_18606_18672 (by decide +kernel)
theorem done_p4_18678 : p4_18678.accept 4 ⟨⟨112640000000,115200000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18693 : p4_18693.accept 4 ⟨⟨115200000000,117760000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18678_18709 : f4_18678_18709.accept 4 ⟨⟨112640000000,117760000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18678 done_p4_18693 (by decide +kernel)
theorem done_f4_18570_18709 : f4_18570_18709.accept 4 ⟨⟨112640000000,117760000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18570_18672 done_f4_18678_18709 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
