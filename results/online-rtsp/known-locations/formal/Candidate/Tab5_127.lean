import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_16275 : p5_16275.accept 5 ⟨⟨61440000000,66560000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16290 : p5_16290.accept 5 ⟨⟨61440000000,66560000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16275_16301 : f5_16275_16301.accept 5 ⟨⟨61440000000,66560000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16275 done_p5_16290 (by decide +kernel)
theorem done_p5_16306 : p5_16306.accept 5 ⟨⟨66560000000,71680000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16321 : p5_16321.accept 5 ⟨⟨66560000000,71680000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16306_16332 : f5_16306_16332.accept 5 ⟨⟨66560000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16306 done_p5_16321 (by decide +kernel)
theorem done_f5_16275_16332 : f5_16275_16332.accept 5 ⟨⟨61440000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16275_16301 done_f5_16306_16332 (by decide +kernel)
theorem done_p5_16338 : p5_16338.accept 5 ⟨⟨61440000000,66560000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16353 : p5_16353.accept 5 ⟨⟨61440000000,66560000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16338_16364 : f5_16338_16364.accept 5 ⟨⟨61440000000,66560000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16338 done_p5_16353 (by decide +kernel)
theorem done_p5_16369 : p5_16369.accept 5 ⟨⟨66560000000,71680000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16384 : p5_16384.accept 5 ⟨⟨66560000000,71680000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16369_16395 : f5_16369_16395.accept 5 ⟨⟨66560000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16369 done_p5_16384 (by decide +kernel)
theorem done_f5_16338_16395 : f5_16338_16395.accept 5 ⟨⟨61440000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16338_16364 done_f5_16369_16395 (by decide +kernel)
theorem done_f5_16275_16395 : f5_16275_16395.accept 5 ⟨⟨61440000000,71680000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_16275_16332 done_f5_16338_16395 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
