import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_3153 : p0_3153.accept 0 ⟨⟨30720000000,33280000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3168 : p0_3168.accept 0 ⟨⟨33280000000,35840000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3153_3185 : f0_3153_3185.accept 0 ⟨⟨30720000000,35840000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3153 done_p0_3168 (by decide +kernel)
theorem done_p0_3190 : p0_3190.accept 0 ⟨⟨30720000000,33280000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3203 : p0_3203.accept 0 ⟨⟨33280000000,35840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3190_3214 : f0_3190_3214.accept 0 ⟨⟨30720000000,35840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3190 done_p0_3203 (by decide +kernel)
theorem done_f0_3153_3214 : f0_3153_3214.accept 0 ⟨⟨30720000000,35840000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3153_3185 done_f0_3190_3214 (by decide +kernel)
theorem done_p0_3221 : p0_3221.accept 0 ⟨⟨35840000000,38400000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3236 : p0_3236.accept 0 ⟨⟨35840000000,38400000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3221_3247 : f0_3221_3247.accept 0 ⟨⟨35840000000,38400000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3221 done_p0_3236 (by decide +kernel)
theorem done_p0_3252 : p0_3252.accept 0 ⟨⟨38400000000,40960000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3267 : p0_3267.accept 0 ⟨⟨38400000000,40960000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3252_3278 : f0_3252_3278.accept 0 ⟨⟨38400000000,40960000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3252 done_p0_3267 (by decide +kernel)
theorem done_f0_3221_3278 : f0_3221_3278.accept 0 ⟨⟨35840000000,40960000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3221_3247 done_f0_3252_3278 (by decide +kernel)
theorem done_p0_3284 : p0_3284.accept 0 ⟨⟨35840000000,38400000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3305 : p0_3305.accept 0 ⟨⟨38400000000,40960000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3320 : p0_3320.accept 0 ⟨⟨38400000000,40960000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3305_3329 : f0_3305_3329.accept 0 ⟨⟨38400000000,40960000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3305 done_p0_3320 (by decide +kernel)
theorem done_f0_3284_3329 : f0_3284_3329.accept 0 ⟨⟨35840000000,40960000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3284 done_f0_3305_3329 (by decide +kernel)
theorem done_f0_3221_3329 : f0_3221_3329.accept 0 ⟨⟨35840000000,40960000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3221_3278 done_f0_3284_3329 (by decide +kernel)
theorem done_f0_3153_3329 : f0_3153_3329.accept 0 ⟨⟨30720000000,40960000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3153_3214 done_f0_3221_3329 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
