import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_21114 : p5_21114.accept 5 ⟨⟨102400000000,107520000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21129 : p5_21129.accept 5 ⟨⟨102400000000,107520000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21114_21140 : f5_21114_21140.accept 5 ⟨⟨102400000000,107520000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21114 done_p5_21129 (by decide +kernel)
theorem done_p5_21143 : p5_21143.accept 5 ⟨⟨107520000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21114_21153 : f5_21114_21153.accept 5 ⟨⟨102400000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21114_21140 done_p5_21143 (by decide +kernel)
theorem done_p5_21159 : p5_21159.accept 5 ⟨⟨102400000000,107520000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21174 : p5_21174.accept 5 ⟨⟨102400000000,107520000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21159_21185 : f5_21159_21185.accept 5 ⟨⟨102400000000,107520000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21159 done_p5_21174 (by decide +kernel)
theorem done_p5_21190 : p5_21190.accept 5 ⟨⟨107520000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21159_21204 : f5_21159_21204.accept 5 ⟨⟨102400000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21159_21185 done_p5_21190 (by decide +kernel)
theorem done_f5_21114_21204 : f5_21114_21204.accept 5 ⟨⟨102400000000,112640000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_21114_21153 done_f5_21159_21204 (by decide +kernel)
theorem done_p5_21207 : p5_21207.accept 5 ⟨⟨112640000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21114_21211 : f5_21114_21211.accept 5 ⟨⟨102400000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21114_21204 done_p5_21207 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
