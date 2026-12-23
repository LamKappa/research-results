import Candidate.Sheet2_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_9930 : p2_9930.accept 2 ⟨⟨81920000000,92160000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9948 : p2_9948.accept 2 ⟨⟨92160000000,102400000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9930_9964 : f2_9930_9964.accept 2 ⟨⟨81920000000,102400000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9930 done_p2_9948 (by decide +kernel)
theorem done_p2_9968 : p2_9968.accept 2 ⟨⟨81920000000,102400000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9930_9983 : f2_9930_9983.accept 2 ⟨⟨81920000000,102400000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9930_9964 done_p2_9968 (by decide +kernel)
theorem done_p2_9988 : p2_9988.accept 2 ⟨⟨102400000000,112640000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9998 : p2_9998.accept 2 ⟨⟨112640000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9988_10015 : f2_9988_10015.accept 2 ⟨⟨102400000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9988 done_p2_9998 (by decide +kernel)
theorem done_p2_10019 : p2_10019.accept 2 ⟨⟨102400000000,122880000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9988_10034 : f2_9988_10034.accept 2 ⟨⟨102400000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9988_10015 done_p2_10019 (by decide +kernel)
theorem done_f2_9930_10034 : f2_9930_10034.accept 2 ⟨⟨81920000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9930_9983 done_f2_9988_10034 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
