import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_11181 : p0_11181.accept 0 ⟨⟨81920000000,102400000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11196 : p0_11196.accept 0 ⟨⟨81920000000,102400000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11181_11207 : f0_11181_11207.accept 0 ⟨⟨81920000000,102400000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_11181 done_p0_11196 (by decide +kernel)
theorem done_p0_11212 : p0_11212.accept 0 ⟨⟨102400000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11227 : p0_11227.accept 0 ⟨⟨102400000000,122880000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11212_11238 : f0_11212_11238.accept 0 ⟨⟨102400000000,122880000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_11212 done_p0_11227 (by decide +kernel)
theorem done_f0_11181_11238 : f0_11181_11238.accept 0 ⟨⟨81920000000,122880000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_11181_11207 done_f0_11212_11238 (by decide +kernel)
theorem done_p0_11244 : p0_11244.accept 0 ⟨⟨81920000000,102400000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11259 : p0_11259.accept 0 ⟨⟨81920000000,102400000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11244_11270 : f0_11244_11270.accept 0 ⟨⟨81920000000,102400000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_11244 done_p0_11259 (by decide +kernel)
theorem done_p0_11275 : p0_11275.accept 0 ⟨⟨102400000000,122880000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11244_11291 : f0_11244_11291.accept 0 ⟨⟨81920000000,122880000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_11244_11270 done_p0_11275 (by decide +kernel)
theorem done_f0_11181_11291 : f0_11181_11291.accept 0 ⟨⟨81920000000,122880000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_11181_11238 done_f0_11244_11291 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
