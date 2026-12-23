import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_14215 : p1_14215.accept 1 ⟨⟨81920000000,92160000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14235 : p1_14235.accept 1 ⟨⟨92160000000,102400000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14215_14245 : f1_14215_14245.accept 1 ⟨⟨81920000000,102400000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_14215 done_p1_14235 (by decide +kernel)
theorem done_p1_14249 : p1_14249.accept 1 ⟨⟨81920000000,102400000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14215_14268 : f1_14215_14268.accept 1 ⟨⟨81920000000,102400000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_14215_14245 done_p1_14249 (by decide +kernel)
theorem done_p1_14275 : p1_14275.accept 1 ⟨⟨102400000000,112640000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14288 : p1_14288.accept 1 ⟨⟨112640000000,122880000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14275_14300 : f1_14275_14300.accept 1 ⟨⟨102400000000,122880000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_14275 done_p1_14288 (by decide +kernel)
theorem done_p1_14305 : p1_14305.accept 1 ⟨⟨102400000000,122880000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14275_14323 : f1_14275_14323.accept 1 ⟨⟨102400000000,122880000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_14275_14300 done_p1_14305 (by decide +kernel)
theorem done_f1_14215_14323 : f1_14215_14323.accept 1 ⟨⟨81920000000,122880000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14215_14268 done_f1_14275_14323 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
