import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_2879 : p0_2879.accept 0 ⟨⟨35840000000,38400000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2901 : p0_2901.accept 0 ⟨⟨35840000000,38400000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2879_2912 : f0_2879_2912.accept 0 ⟨⟨35840000000,38400000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2879 done_p0_2901 (by decide +kernel)
theorem done_p0_2916 : p0_2916.accept 0 ⟨⟨38400000000,40960000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2926 : p0_2926.accept 0 ⟨⟨38400000000,40960000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2916_2941 : f0_2916_2941.accept 0 ⟨⟨38400000000,40960000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2916 done_p0_2926 (by decide +kernel)
theorem done_f0_2879_2941 : f0_2879_2941.accept 0 ⟨⟨35840000000,40960000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2879_2912 done_f0_2916_2941 (by decide +kernel)
theorem done_p0_2947 : p0_2947.accept 0 ⟨⟨35840000000,38400000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2962 : p0_2962.accept 0 ⟨⟨35840000000,38400000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2947_2973 : f0_2947_2973.accept 0 ⟨⟨35840000000,38400000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2947 done_p0_2962 (by decide +kernel)
theorem done_p0_2978 : p0_2978.accept 0 ⟨⟨38400000000,40960000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2993 : p0_2993.accept 0 ⟨⟨38400000000,40960000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2978_3004 : f0_2978_3004.accept 0 ⟨⟨38400000000,40960000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2978 done_p0_2993 (by decide +kernel)
theorem done_f0_2947_3004 : f0_2947_3004.accept 0 ⟨⟨35840000000,40960000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2947_2973 done_f0_2978_3004 (by decide +kernel)
theorem done_f0_2879_3004 : f0_2879_3004.accept 0 ⟨⟨35840000000,40960000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_2879_2941 done_f0_2947_3004 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
