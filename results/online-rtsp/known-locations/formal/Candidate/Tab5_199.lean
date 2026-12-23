import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_25059 : p5_25059.accept 5 ⟨⟨102400000000,107520000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25074 : p5_25074.accept 5 ⟨⟨102400000000,107520000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25059_25085 : f5_25059_25085.accept 5 ⟨⟨102400000000,107520000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25059 done_p5_25074 (by decide +kernel)
theorem done_p5_25090 : p5_25090.accept 5 ⟨⟨107520000000,112640000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25105 : p5_25105.accept 5 ⟨⟨107520000000,112640000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25090_25116 : f5_25090_25116.accept 5 ⟨⟨107520000000,112640000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25090 done_p5_25105 (by decide +kernel)
theorem done_f5_25059_25116 : f5_25059_25116.accept 5 ⟨⟨102400000000,112640000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25059_25085 done_f5_25090_25116 (by decide +kernel)
theorem done_p5_25122 : p5_25122.accept 5 ⟨⟨102400000000,107520000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25137 : p5_25137.accept 5 ⟨⟨102400000000,107520000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25122_25146 : f5_25122_25146.accept 5 ⟨⟨102400000000,107520000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25122 done_p5_25137 (by decide +kernel)
theorem done_p5_25151 : p5_25151.accept 5 ⟨⟨107520000000,112640000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25166 : p5_25166.accept 5 ⟨⟨107520000000,112640000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25151_25177 : f5_25151_25177.accept 5 ⟨⟨107520000000,112640000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25151 done_p5_25166 (by decide +kernel)
theorem done_f5_25122_25177 : f5_25122_25177.accept 5 ⟨⟨102400000000,112640000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25122_25146 done_f5_25151_25177 (by decide +kernel)
theorem done_f5_25059_25177 : f5_25059_25177.accept 5 ⟨⟨102400000000,112640000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25059_25116 done_f5_25122_25177 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
