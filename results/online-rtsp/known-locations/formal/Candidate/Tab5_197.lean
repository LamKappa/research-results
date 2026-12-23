import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24815 : p5_24815.accept 5 ⟨⟨92160000000,97280000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24830 : p5_24830.accept 5 ⟨⟨92160000000,97280000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24815_24841 : f5_24815_24841.accept 5 ⟨⟨92160000000,97280000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24815 done_p5_24830 (by decide +kernel)
theorem done_p5_24846 : p5_24846.accept 5 ⟨⟨97280000000,102400000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24861 : p5_24861.accept 5 ⟨⟨97280000000,102400000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24846_24872 : f5_24846_24872.accept 5 ⟨⟨97280000000,102400000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24846 done_p5_24861 (by decide +kernel)
theorem done_f5_24815_24872 : f5_24815_24872.accept 5 ⟨⟨92160000000,102400000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24815_24841 done_f5_24846_24872 (by decide +kernel)
theorem done_p5_24878 : p5_24878.accept 5 ⟨⟨92160000000,97280000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24893 : p5_24893.accept 5 ⟨⟨92160000000,97280000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24878_24904 : f5_24878_24904.accept 5 ⟨⟨92160000000,97280000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24878 done_p5_24893 (by decide +kernel)
theorem done_p5_24909 : p5_24909.accept 5 ⟨⟨97280000000,102400000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24878_24931 : f5_24878_24931.accept 5 ⟨⟨92160000000,102400000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24878_24904 done_p5_24909 (by decide +kernel)
theorem done_f5_24815_24931 : f5_24815_24931.accept 5 ⟨⟨92160000000,102400000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_24815_24872 done_f5_24878_24931 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
