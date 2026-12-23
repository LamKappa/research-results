import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_2836 : p1_2836.accept 1 ⟨⟨20480000000,23040000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2851 : p1_2851.accept 1 ⟨⟨20480000000,23040000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2836_2860 : f1_2836_2860.accept 1 ⟨⟨20480000000,23040000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2836 done_p1_2851 (by decide +kernel)
theorem done_p1_2865 : p1_2865.accept 1 ⟨⟨23040000000,25600000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2884 : p1_2884.accept 1 ⟨⟨23040000000,25600000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2865_2895 : f1_2865_2895.accept 1 ⟨⟨23040000000,25600000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2865 done_p1_2884 (by decide +kernel)
theorem done_f1_2836_2895 : f1_2836_2895.accept 1 ⟨⟨20480000000,25600000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2836_2860 done_f1_2865_2895 (by decide +kernel)
theorem done_p1_2900 : p1_2900.accept 1 ⟨⟨20480000000,23040000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2920 : p1_2920.accept 1 ⟨⟨23040000000,25600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2900_2936 : f1_2900_2936.accept 1 ⟨⟨20480000000,25600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_2900 done_p1_2920 (by decide +kernel)
theorem done_f1_2836_2936 : f1_2836_2936.accept 1 ⟨⟨20480000000,25600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2836_2895 done_f1_2900_2936 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
