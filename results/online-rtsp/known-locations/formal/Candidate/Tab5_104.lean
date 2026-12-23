import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_13194 : p5_13194.accept 5 ⟨⟨71680000000,74240000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13209 : p5_13209.accept 5 ⟨⟨71680000000,74240000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13194_13220 : f5_13194_13220.accept 5 ⟨⟨71680000000,74240000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13194 done_p5_13209 (by decide +kernel)
theorem done_p5_13224 : p5_13224.accept 5 ⟨⟨74240000000,76800000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13194_13247 : f5_13194_13247.accept 5 ⟨⟨71680000000,76800000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13194_13220 done_p5_13224 (by decide +kernel)
theorem done_p5_13253 : p5_13253.accept 5 ⟨⟨71680000000,74240000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13268 : p5_13268.accept 5 ⟨⟨71680000000,74240000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13253_13279 : f5_13253_13279.accept 5 ⟨⟨71680000000,74240000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13253 done_p5_13268 (by decide +kernel)
theorem done_p5_13284 : p5_13284.accept 5 ⟨⟨74240000000,76800000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13299 : p5_13299.accept 5 ⟨⟨74240000000,76800000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13284_13310 : f5_13284_13310.accept 5 ⟨⟨74240000000,76800000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13284 done_p5_13299 (by decide +kernel)
theorem done_f5_13253_13310 : f5_13253_13310.accept 5 ⟨⟨71680000000,76800000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13253_13279 done_f5_13284_13310 (by decide +kernel)
theorem done_f5_13194_13310 : f5_13194_13310.accept 5 ⟨⟨71680000000,76800000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_13194_13247 done_f5_13253_13310 (by decide +kernel)
theorem done_p5_13317 : p5_13317.accept 5 ⟨⟨76800000000,79360000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13339 : p5_13339.accept 5 ⟨⟨79360000000,81920000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13317_13346 : f5_13317_13346.accept 5 ⟨⟨76800000000,81920000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_13317 done_p5_13339 (by decide +kernel)
theorem done_p5_13351 : p5_13351.accept 5 ⟨⟨76800000000,81920000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13317_13371 : f5_13317_13371.accept 5 ⟨⟨76800000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_13317_13346 done_p5_13351 (by decide +kernel)
theorem done_f5_13194_13371 : f5_13194_13371.accept 5 ⟨⟨71680000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13194_13310 done_f5_13317_13371 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
