import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5751 : p3_5751.accept 3 ⟨⟨20480000000,25600000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5766 : p3_5766.accept 3 ⟨⟨20480000000,25600000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5751_5775 : f3_5751_5775.accept 3 ⟨⟨20480000000,25600000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5751 done_p3_5766 (by decide +kernel)
theorem done_p3_5780 : p3_5780.accept 3 ⟨⟨25600000000,30720000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5795 : p3_5795.accept 3 ⟨⟨25600000000,30720000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5780_5804 : f3_5780_5804.accept 3 ⟨⟨25600000000,30720000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5780 done_p3_5795 (by decide +kernel)
theorem done_f3_5751_5804 : f3_5751_5804.accept 3 ⟨⟨20480000000,30720000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5751_5775 done_f3_5780_5804 (by decide +kernel)
theorem done_p3_5810 : p3_5810.accept 3 ⟨⟨20480000000,25600000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5835 : p3_5835.accept 3 ⟨⟨25600000000,30720000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5850 : p3_5850.accept 3 ⟨⟨25600000000,30720000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5835_5861 : f3_5835_5861.accept 3 ⟨⟨25600000000,30720000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5835 done_p3_5850 (by decide +kernel)
theorem done_f3_5810_5861 : f3_5810_5861.accept 3 ⟨⟨20480000000,30720000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_5810 done_f3_5835_5861 (by decide +kernel)
theorem done_f3_5751_5861 : f3_5751_5861.accept 3 ⟨⟨20480000000,30720000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5751_5804 done_f3_5810_5861 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
