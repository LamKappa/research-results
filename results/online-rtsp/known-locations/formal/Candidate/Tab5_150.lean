import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_19159 : p5_19159.accept 5 ⟨⟨61440000000,66560000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19174 : p5_19174.accept 5 ⟨⟨61440000000,66560000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19159_19185 : f5_19159_19185.accept 5 ⟨⟨61440000000,66560000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19159 done_p5_19174 (by decide +kernel)
theorem done_p5_19190 : p5_19190.accept 5 ⟨⟨66560000000,71680000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19205 : p5_19205.accept 5 ⟨⟨66560000000,71680000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19190_19216 : f5_19190_19216.accept 5 ⟨⟨66560000000,71680000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19190 done_p5_19205 (by decide +kernel)
theorem done_f5_19159_19216 : f5_19159_19216.accept 5 ⟨⟨61440000000,71680000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19159_19185 done_f5_19190_19216 (by decide +kernel)
theorem done_p5_19222 : p5_19222.accept 5 ⟨⟨61440000000,66560000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19237 : p5_19237.accept 5 ⟨⟨61440000000,66560000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19222_19248 : f5_19222_19248.accept 5 ⟨⟨61440000000,66560000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19222 done_p5_19237 (by decide +kernel)
theorem done_p5_19253 : p5_19253.accept 5 ⟨⟨66560000000,71680000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19268 : p5_19268.accept 5 ⟨⟨66560000000,71680000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19253_19279 : f5_19253_19279.accept 5 ⟨⟨66560000000,71680000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19253 done_p5_19268 (by decide +kernel)
theorem done_f5_19222_19279 : f5_19222_19279.accept 5 ⟨⟨61440000000,71680000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19222_19248 done_f5_19253_19279 (by decide +kernel)
theorem done_f5_19159_19279 : f5_19159_19279.accept 5 ⟨⟨61440000000,71680000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19159_19216 done_f5_19222_19279 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
