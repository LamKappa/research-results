import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_10199 : p0_10199.accept 0 ⟨⟨81920000000,92160000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10213 : p0_10213.accept 0 ⟨⟨81920000000,92160000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10199_10227 : f0_10199_10227.accept 0 ⟨⟨81920000000,92160000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10199 done_p0_10213 (by decide +kernel)
theorem done_p0_10231 : p0_10231.accept 0 ⟨⟨92160000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10199_10246 : f0_10199_10246.accept 0 ⟨⟨81920000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10199_10227 done_p0_10231 (by decide +kernel)
theorem done_p0_10253 : p0_10253.accept 0 ⟨⟨81920000000,92160000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10278 : p0_10278.accept 0 ⟨⟨81920000000,87040000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10293 : p0_10293.accept 0 ⟨⟨87040000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10278_10302 : f0_10278_10302.accept 0 ⟨⟨81920000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10278 done_p0_10293 (by decide +kernel)
theorem done_f0_10253_10302 : f0_10253_10302.accept 0 ⟨⟨81920000000,92160000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10253 done_f0_10278_10302 (by decide +kernel)
theorem done_p0_10307 : p0_10307.accept 0 ⟨⟨92160000000,102400000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10324 : p0_10324.accept 0 ⟨⟨92160000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10307_10337 : f0_10307_10337.accept 0 ⟨⟨92160000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10307 done_p0_10324 (by decide +kernel)
theorem done_f0_10253_10337 : f0_10253_10337.accept 0 ⟨⟨81920000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10253_10302 done_f0_10307_10337 (by decide +kernel)
theorem done_f0_10199_10337 : f0_10199_10337.accept 0 ⟨⟨81920000000,102400000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10199_10246 done_f0_10253_10337 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
