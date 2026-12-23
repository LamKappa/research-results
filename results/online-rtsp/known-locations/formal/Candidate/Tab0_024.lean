import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_3013 : p0_3013.accept 0 ⟨⟨20480000000,25600000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3028 : p0_3028.accept 0 ⟨⟨20480000000,25600000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3013_3039 : f0_3013_3039.accept 0 ⟨⟨20480000000,25600000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3013 done_p0_3028 (by decide +kernel)
theorem done_p0_3045 : p0_3045.accept 0 ⟨⟨25600000000,30720000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3071 : p0_3071.accept 0 ⟨⟨25600000000,30720000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3045_3082 : f0_3045_3082.accept 0 ⟨⟨25600000000,30720000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3045 done_p0_3071 (by decide +kernel)
theorem done_f0_3013_3082 : f0_3013_3082.accept 0 ⟨⟨20480000000,30720000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3013_3039 done_f0_3045_3082 (by decide +kernel)
theorem done_p0_3088 : p0_3088.accept 0 ⟨⟨20480000000,25600000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3103 : p0_3103.accept 0 ⟨⟨20480000000,25600000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3088_3114 : f0_3088_3114.accept 0 ⟨⟨20480000000,25600000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3088 done_p0_3103 (by decide +kernel)
theorem done_p0_3119 : p0_3119.accept 0 ⟨⟨25600000000,30720000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3134 : p0_3134.accept 0 ⟨⟨25600000000,30720000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3119_3145 : f0_3119_3145.accept 0 ⟨⟨25600000000,30720000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3119 done_p0_3134 (by decide +kernel)
theorem done_f0_3088_3145 : f0_3088_3145.accept 0 ⟨⟨20480000000,30720000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3088_3114 done_f0_3119_3145 (by decide +kernel)
theorem done_f0_3013_3145 : f0_3013_3145.accept 0 ⟨⟨20480000000,30720000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3013_3082 done_f0_3088_3145 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
