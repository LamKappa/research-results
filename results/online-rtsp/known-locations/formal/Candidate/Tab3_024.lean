import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_2999 : p3_2999.accept 3 ⟨⟨30720000000,33280000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3013 : p3_3013.accept 3 ⟨⟨30720000000,33280000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2999_3023 : f3_2999_3023.accept 3 ⟨⟨30720000000,33280000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2999 done_p3_3013 (by decide +kernel)
theorem done_p3_3028 : p3_3028.accept 3 ⟨⟨33280000000,35840000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3043 : p3_3043.accept 3 ⟨⟨33280000000,35840000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3028_3054 : f3_3028_3054.accept 3 ⟨⟨33280000000,35840000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3028 done_p3_3043 (by decide +kernel)
theorem done_f3_2999_3054 : f3_2999_3054.accept 3 ⟨⟨30720000000,35840000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2999_3023 done_f3_3028_3054 (by decide +kernel)
theorem done_p3_3059 : p3_3059.accept 3 ⟨⟨30720000000,33280000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3077 : p3_3077.accept 3 ⟨⟨33280000000,35840000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3094 : p3_3094.accept 3 ⟨⟨33280000000,35840000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3077_3109 : f3_3077_3109.accept 3 ⟨⟨33280000000,35840000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3077 done_p3_3094 (by decide +kernel)
theorem done_f3_3059_3109 : f3_3059_3109.accept 3 ⟨⟨30720000000,35840000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3059 done_f3_3077_3109 (by decide +kernel)
theorem done_f3_2999_3109 : f3_2999_3109.accept 3 ⟨⟨30720000000,35840000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2999_3054 done_f3_3059_3109 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
