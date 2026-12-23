import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_21041 : p3_21041.accept 3 ⟨⟨102400000000,112640000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21056 : p3_21056.accept 3 ⟨⟨102400000000,112640000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21041_21067 : f3_21041_21067.accept 3 ⟨⟨102400000000,112640000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21041 done_p3_21056 (by decide +kernel)
theorem done_p3_21071 : p3_21071.accept 3 ⟨⟨112640000000,122880000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21096 : p3_21096.accept 3 ⟨⟨112640000000,122880000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21071_21108 : f3_21071_21108.accept 3 ⟨⟨112640000000,122880000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21071 done_p3_21096 (by decide +kernel)
theorem done_f3_21041_21108 : f3_21041_21108.accept 3 ⟨⟨102400000000,122880000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_21041_21067 done_f3_21071_21108 (by decide +kernel)
theorem done_p3_21114 : p3_21114.accept 3 ⟨⟨102400000000,112640000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21129 : p3_21129.accept 3 ⟨⟨102400000000,112640000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21114_21140 : f3_21114_21140.accept 3 ⟨⟨102400000000,112640000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21114 done_p3_21129 (by decide +kernel)
theorem done_p3_21144 : p3_21144.accept 3 ⟨⟨112640000000,122880000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21114_21151 : f3_21114_21151.accept 3 ⟨⟨102400000000,122880000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_21114_21140 done_p3_21144 (by decide +kernel)
theorem done_f3_21041_21151 : f3_21041_21151.accept 3 ⟨⟨102400000000,122880000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_21041_21108 done_f3_21114_21151 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
