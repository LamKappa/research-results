import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_2792 : p4_2792.accept 4 ⟨⟨51200000000,53760000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2811 : p4_2811.accept 4 ⟨⟨51200000000,52480000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2827 : p4_2827.accept 4 ⟨⟨52480000000,53760000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2811_2842 : f4_2811_2842.accept 4 ⟨⟨51200000000,53760000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2811 done_p4_2827 (by decide +kernel)
theorem done_f4_2792_2842 : f4_2792_2842.accept 4 ⟨⟨51200000000,53760000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2792 done_f4_2811_2842 (by decide +kernel)
theorem done_p4_2847 : p4_2847.accept 4 ⟨⟨53760000000,56320000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2860 : p4_2860.accept 4 ⟨⟨53760000000,56320000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2847_2873 : f4_2847_2873.accept 4 ⟨⟨53760000000,56320000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2847 done_p4_2860 (by decide +kernel)
theorem done_f4_2792_2873 : f4_2792_2873.accept 4 ⟨⟨51200000000,56320000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2792_2842 done_f4_2847_2873 (by decide +kernel)
theorem done_p4_2878 : p4_2878.accept 4 ⟨⟨51200000000,53760000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2893 : p4_2893.accept 4 ⟨⟨51200000000,53760000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2878_2903 : f4_2878_2903.accept 4 ⟨⟨51200000000,53760000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2878 done_p4_2893 (by decide +kernel)
theorem done_p4_2910 : p4_2910.accept 4 ⟨⟨53760000000,55040000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2927 : p4_2927.accept 4 ⟨⟨55040000000,56320000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2910_2937 : f4_2910_2937.accept 4 ⟨⟨53760000000,56320000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2910 done_p4_2927 (by decide +kernel)
theorem done_p4_2943 : p4_2943.accept 4 ⟨⟨53760000000,55040000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2962 : p4_2962.accept 4 ⟨⟨55040000000,56320000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2943_2976 : f4_2943_2976.accept 4 ⟨⟨53760000000,56320000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2943 done_p4_2962 (by decide +kernel)
theorem done_f4_2910_2976 : f4_2910_2976.accept 4 ⟨⟨53760000000,56320000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2910_2937 done_f4_2943_2976 (by decide +kernel)
theorem done_f4_2878_2976 : f4_2878_2976.accept 4 ⟨⟨51200000000,56320000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2878_2903 done_f4_2910_2976 (by decide +kernel)
theorem done_f4_2792_2976 : f4_2792_2976.accept 4 ⟨⟨51200000000,56320000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2792_2873 done_f4_2878_2976 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
