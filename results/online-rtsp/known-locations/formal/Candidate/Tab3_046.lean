import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5868 : p3_5868.accept 3 ⟨⟨30720000000,35840000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5883 : p3_5883.accept 3 ⟨⟨30720000000,35840000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5868_5894 : f3_5868_5894.accept 3 ⟨⟨30720000000,35840000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5868 done_p3_5883 (by decide +kernel)
theorem done_p3_5897 : p3_5897.accept 3 ⟨⟨35840000000,40960000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5868_5911 : f3_5868_5911.accept 3 ⟨⟨30720000000,40960000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5868_5894 done_p3_5897 (by decide +kernel)
theorem done_p3_5917 : p3_5917.accept 3 ⟨⟨30720000000,35840000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5932 : p3_5932.accept 3 ⟨⟨30720000000,35840000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5917_5943 : f3_5917_5943.accept 3 ⟨⟨30720000000,35840000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5917 done_p3_5932 (by decide +kernel)
theorem done_p3_5946 : p3_5946.accept 3 ⟨⟨35840000000,40960000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5917_5950 : f3_5917_5950.accept 3 ⟨⟨30720000000,40960000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5917_5943 done_p3_5946 (by decide +kernel)
theorem done_f3_5868_5950 : f3_5868_5950.accept 3 ⟨⟨30720000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5868_5911 done_f3_5917_5950 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
