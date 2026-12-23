import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_11095 : p4_11095.accept 4 ⟨⟨71680000000,76800000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11119 : p4_11119.accept 4 ⟨⟨76800000000,81920000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11132 : p4_11132.accept 4 ⟨⟨76800000000,81920000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11119_11143 : f4_11119_11143.accept 4 ⟨⟨76800000000,81920000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11119 done_p4_11132 (by decide +kernel)
theorem done_f4_11095_11143 : f4_11095_11143.accept 4 ⟨⟨71680000000,81920000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11095 done_f4_11119_11143 (by decide +kernel)
theorem done_p4_11149 : p4_11149.accept 4 ⟨⟨71680000000,76800000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11174 : p4_11174.accept 4 ⟨⟨76800000000,81920000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11149_11196 : f4_11149_11196.accept 4 ⟨⟨71680000000,81920000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11149 done_p4_11174 (by decide +kernel)
theorem done_f4_11095_11196 : f4_11095_11196.accept 4 ⟨⟨71680000000,81920000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11095_11143 done_f4_11149_11196 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
