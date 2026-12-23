import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_21158 : p3_21158.accept 3 ⟨⟨81920000000,92160000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21176 : p3_21176.accept 3 ⟨⟨92160000000,102400000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21191 : p3_21191.accept 3 ⟨⟨92160000000,102400000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21176_21200 : f3_21176_21200.accept 3 ⟨⟨92160000000,102400000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21176 done_p3_21191 (by decide +kernel)
theorem done_f3_21158_21200 : f3_21158_21200.accept 3 ⟨⟨81920000000,102400000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_21158 done_f3_21176_21200 (by decide +kernel)
theorem done_p3_21205 : p3_21205.accept 3 ⟨⟨81920000000,92160000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21220 : p3_21220.accept 3 ⟨⟨92160000000,102400000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21205_21239 : f3_21205_21239.accept 3 ⟨⟨81920000000,102400000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_21205 done_p3_21220 (by decide +kernel)
theorem done_f3_21158_21239 : f3_21158_21239.accept 3 ⟨⟨81920000000,102400000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_21158_21200 done_f3_21205_21239 (by decide +kernel)
theorem done_p3_21246 : p3_21246.accept 3 ⟨⟨102400000000,112640000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21267 : p3_21267.accept 3 ⟨⟨112640000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21246_21271 : f3_21246_21271.accept 3 ⟨⟨102400000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_21246 done_p3_21267 (by decide +kernel)
theorem done_p3_21277 : p3_21277.accept 3 ⟨⟨102400000000,122880000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21246_21298 : f3_21246_21298.accept 3 ⟨⟨102400000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_21246_21271 done_p3_21277 (by decide +kernel)
theorem done_f3_21158_21298 : f3_21158_21298.accept 3 ⟨⟨81920000000,122880000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_21158_21239 done_f3_21246_21298 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
