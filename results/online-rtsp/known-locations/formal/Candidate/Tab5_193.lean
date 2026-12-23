import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24465 : p5_24465.accept 5 ⟨⟨122880000000,128000000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24478 : p5_24478.accept 5 ⟨⟨122880000000,128000000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24465_24489 : f5_24465_24489.accept 5 ⟨⟨122880000000,128000000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24465 done_p5_24478 (by decide +kernel)
theorem done_p5_24491 : p5_24491.accept 5 ⟨⟨128000000000,133120000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24465_24492 : f5_24465_24492.accept 5 ⟨⟨122880000000,133120000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24465_24489 done_p5_24491 (by decide +kernel)
theorem done_p5_24498 : p5_24498.accept 5 ⟨⟨122880000000,128000000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24513 : p5_24513.accept 5 ⟨⟨122880000000,128000000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24498_24524 : f5_24498_24524.accept 5 ⟨⟨122880000000,128000000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24498 done_p5_24513 (by decide +kernel)
theorem done_p5_24527 : p5_24527.accept 5 ⟨⟨128000000000,133120000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24498_24535 : f5_24498_24535.accept 5 ⟨⟨122880000000,133120000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24498_24524 done_p5_24527 (by decide +kernel)
theorem done_f5_24465_24535 : f5_24465_24535.accept 5 ⟨⟨122880000000,133120000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_24465_24492 done_f5_24498_24535 (by decide +kernel)
theorem done_p5_24538 : p5_24538.accept 5 ⟨⟨133120000000,143360000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24465_24542 : f5_24465_24542.accept 5 ⟨⟨122880000000,143360000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24465_24535 done_p5_24538 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
