import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_5665 : p1_5665.accept 1 ⟨⟨20480000000,30720000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5690 : p1_5690.accept 1 ⟨⟨20480000000,30720000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5665_5710 : f1_5665_5710.accept 1 ⟨⟨20480000000,30720000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5665 done_p1_5690 (by decide +kernel)
theorem done_p1_5715 : p1_5715.accept 1 ⟨⟨30720000000,40960000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5736 : p1_5736.accept 1 ⟨⟨30720000000,40960000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5715_5751 : f1_5715_5751.accept 1 ⟨⟨30720000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5715 done_p1_5736 (by decide +kernel)
theorem done_f1_5665_5751 : f1_5665_5751.accept 1 ⟨⟨20480000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5665_5710 done_f1_5715_5751 (by decide +kernel)
theorem done_p1_5758 : p1_5758.accept 1 ⟨⟨20480000000,30720000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5776 : p1_5776.accept 1 ⟨⟨20480000000,30720000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5758_5787 : f1_5758_5787.accept 1 ⟨⟨20480000000,30720000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5758 done_p1_5776 (by decide +kernel)
theorem done_p1_5792 : p1_5792.accept 1 ⟨⟨30720000000,40960000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5807 : p1_5807.accept 1 ⟨⟨30720000000,40960000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5792_5818 : f1_5792_5818.accept 1 ⟨⟨30720000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5792 done_p1_5807 (by decide +kernel)
theorem done_f1_5758_5818 : f1_5758_5818.accept 1 ⟨⟨20480000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5758_5787 done_f1_5792_5818 (by decide +kernel)
theorem done_f1_5665_5818 : f1_5665_5818.accept 1 ⟨⟨20480000000,40960000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5665_5751 done_f1_5758_5818 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
