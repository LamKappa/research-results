import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_6436 : p4_6436.accept 4 ⟨⟨71680000000,74240000000⟩,⟨122880000000,125440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6451 : p4_6451.accept 4 ⟨⟨71680000000,74240000000⟩,⟨125440000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6436_6462 : f4_6436_6462.accept 4 ⟨⟨71680000000,74240000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6436 done_p4_6451 (by decide +kernel)
theorem done_p4_6467 : p4_6467.accept 4 ⟨⟨74240000000,76800000000⟩,⟨122880000000,125440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6482 : p4_6482.accept 4 ⟨⟨74240000000,76800000000⟩,⟨125440000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6467_6493 : f4_6467_6493.accept 4 ⟨⟨74240000000,76800000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6467 done_p4_6482 (by decide +kernel)
theorem done_f4_6436_6493 : f4_6436_6493.accept 4 ⟨⟨71680000000,76800000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6436_6462 done_f4_6467_6493 (by decide +kernel)
theorem done_p4_6499 : p4_6499.accept 4 ⟨⟨71680000000,74240000000⟩,⟨128000000000,130560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6523 : p4_6523.accept 4 ⟨⟨71680000000,74240000000⟩,⟨130560000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6499_6541 : f4_6499_6541.accept 4 ⟨⟨71680000000,74240000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6499 done_p4_6523 (by decide +kernel)
theorem done_p4_6546 : p4_6546.accept 4 ⟨⟨74240000000,76800000000⟩,⟨128000000000,130560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6561 : p4_6561.accept 4 ⟨⟨74240000000,76800000000⟩,⟨130560000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6546_6578 : f4_6546_6578.accept 4 ⟨⟨74240000000,76800000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6546 done_p4_6561 (by decide +kernel)
theorem done_f4_6499_6578 : f4_6499_6578.accept 4 ⟨⟨71680000000,76800000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6499_6541 done_f4_6546_6578 (by decide +kernel)
theorem done_f4_6436_6578 : f4_6436_6578.accept 4 ⟨⟨71680000000,76800000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6436_6493 done_f4_6499_6578 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
