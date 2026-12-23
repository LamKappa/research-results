import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_2868 : p3_2868.accept 3 ⟨⟨30720000000,35840000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2894 : p3_2894.accept 3 ⟨⟨30720000000,33280000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2920 : p3_2920.accept 3 ⟨⟨33280000000,35840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2894_2938 : f3_2894_2938.accept 3 ⟨⟨30720000000,35840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2894 done_p3_2920 (by decide +kernel)
theorem done_f3_2868_2938 : f3_2868_2938.accept 3 ⟨⟨30720000000,35840000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2868 done_f3_2894_2938 (by decide +kernel)
theorem done_p3_2943 : p3_2943.accept 3 ⟨⟨35840000000,40960000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2961 : p3_2961.accept 3 ⟨⟨35840000000,38400000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2978 : p3_2978.accept 3 ⟨⟨38400000000,40960000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2961_2991 : f3_2961_2991.accept 3 ⟨⟨35840000000,40960000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2961 done_p3_2978 (by decide +kernel)
theorem done_f3_2943_2991 : f3_2943_2991.accept 3 ⟨⟨35840000000,40960000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2943 done_f3_2961_2991 (by decide +kernel)
theorem done_f3_2868_2991 : f3_2868_2991.accept 3 ⟨⟨30720000000,40960000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2868_2938 done_f3_2943_2991 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
