import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_20301 : p5_20301.accept 5 ⟨⟨92160000000,97280000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20316 : p5_20316.accept 5 ⟨⟨92160000000,97280000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20301_20327 : f5_20301_20327.accept 5 ⟨⟨92160000000,97280000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20301 done_p5_20316 (by decide +kernel)
theorem done_p5_20332 : p5_20332.accept 5 ⟨⟨97280000000,102400000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20347 : p5_20347.accept 5 ⟨⟨97280000000,102400000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20332_20358 : f5_20332_20358.accept 5 ⟨⟨97280000000,102400000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20332 done_p5_20347 (by decide +kernel)
theorem done_f5_20301_20358 : f5_20301_20358.accept 5 ⟨⟨92160000000,102400000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20301_20327 done_f5_20332_20358 (by decide +kernel)
theorem done_p5_20364 : p5_20364.accept 5 ⟨⟨92160000000,97280000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20379 : p5_20379.accept 5 ⟨⟨92160000000,97280000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20364_20390 : f5_20364_20390.accept 5 ⟨⟨92160000000,97280000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20364 done_p5_20379 (by decide +kernel)
theorem done_p5_20395 : p5_20395.accept 5 ⟨⟨97280000000,102400000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20410 : p5_20410.accept 5 ⟨⟨97280000000,102400000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20395_20421 : f5_20395_20421.accept 5 ⟨⟨97280000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20395 done_p5_20410 (by decide +kernel)
theorem done_f5_20364_20421 : f5_20364_20421.accept 5 ⟨⟨92160000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20364_20390 done_f5_20395_20421 (by decide +kernel)
theorem done_f5_20301_20421 : f5_20301_20421.accept 5 ⟨⟨92160000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20301_20358 done_f5_20364_20421 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
