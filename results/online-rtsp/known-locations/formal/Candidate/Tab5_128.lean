import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_16402 : p5_16402.accept 5 ⟨⟨71680000000,76800000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16417 : p5_16417.accept 5 ⟨⟨71680000000,76800000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16402_16428 : f5_16402_16428.accept 5 ⟨⟨71680000000,76800000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16402 done_p5_16417 (by decide +kernel)
theorem done_p5_16433 : p5_16433.accept 5 ⟨⟨76800000000,81920000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16448 : p5_16448.accept 5 ⟨⟨76800000000,81920000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16433_16459 : f5_16433_16459.accept 5 ⟨⟨76800000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16433 done_p5_16448 (by decide +kernel)
theorem done_f5_16402_16459 : f5_16402_16459.accept 5 ⟨⟨71680000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16402_16428 done_f5_16433_16459 (by decide +kernel)
theorem done_p5_16465 : p5_16465.accept 5 ⟨⟨71680000000,76800000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16480 : p5_16480.accept 5 ⟨⟨71680000000,76800000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16465_16491 : f5_16465_16491.accept 5 ⟨⟨71680000000,76800000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16465 done_p5_16480 (by decide +kernel)
theorem done_p5_16496 : p5_16496.accept 5 ⟨⟨76800000000,81920000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16511 : p5_16511.accept 5 ⟨⟨76800000000,81920000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16496_16522 : f5_16496_16522.accept 5 ⟨⟨76800000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16496 done_p5_16511 (by decide +kernel)
theorem done_f5_16465_16522 : f5_16465_16522.accept 5 ⟨⟨71680000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16465_16491 done_f5_16496_16522 (by decide +kernel)
theorem done_f5_16402_16522 : f5_16402_16522.accept 5 ⟨⟨71680000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_16402_16459 done_f5_16465_16522 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
