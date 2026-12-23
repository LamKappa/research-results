import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_23765 : p4_23765.accept 4 ⟨⟨102400000000,107520000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23792 : p4_23792.accept 4 ⟨⟨107520000000,112640000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23819 : p4_23819.accept 4 ⟨⟨107520000000,112640000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23792_23834 : f4_23792_23834.accept 4 ⟨⟨107520000000,112640000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23792 done_p4_23819 (by decide +kernel)
theorem done_f4_23765_23834 : f4_23765_23834.accept 4 ⟨⟨102400000000,112640000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23765 done_f4_23792_23834 (by decide +kernel)
theorem done_p4_23840 : p4_23840.accept 4 ⟨⟨102400000000,107520000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23862 : p4_23862.accept 4 ⟨⟨107520000000,112640000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23840_23875 : f4_23840_23875.accept 4 ⟨⟨102400000000,112640000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23840 done_p4_23862 (by decide +kernel)
theorem done_f4_23765_23875 : f4_23765_23875.accept 4 ⟨⟨102400000000,112640000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23765_23834 done_f4_23840_23875 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
