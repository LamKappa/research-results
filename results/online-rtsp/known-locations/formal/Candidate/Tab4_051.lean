import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_6585 : p4_6585.accept 4 ⟨⟨76800000000,79360000000⟩,⟨122880000000,125440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6600 : p4_6600.accept 4 ⟨⟨76800000000,79360000000⟩,⟨125440000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6585_6613 : f4_6585_6613.accept 4 ⟨⟨76800000000,79360000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6585 done_p4_6600 (by decide +kernel)
theorem done_p4_6617 : p4_6617.accept 4 ⟨⟨79360000000,81920000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6585_6636 : f4_6585_6636.accept 4 ⟨⟨76800000000,81920000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6585_6613 done_p4_6617 (by decide +kernel)
theorem done_p4_6642 : p4_6642.accept 4 ⟨⟨76800000000,79360000000⟩,⟨128000000000,130560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6657 : p4_6657.accept 4 ⟨⟨76800000000,79360000000⟩,⟨130560000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6642_6668 : f4_6642_6668.accept 4 ⟨⟨76800000000,79360000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6642 done_p4_6657 (by decide +kernel)
theorem done_p4_6673 : p4_6673.accept 4 ⟨⟨79360000000,81920000000⟩,⟨128000000000,130560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6688 : p4_6688.accept 4 ⟨⟨79360000000,81920000000⟩,⟨130560000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6673_6699 : f4_6673_6699.accept 4 ⟨⟨79360000000,81920000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6673 done_p4_6688 (by decide +kernel)
theorem done_f4_6642_6699 : f4_6642_6699.accept 4 ⟨⟨76800000000,81920000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6642_6668 done_f4_6673_6699 (by decide +kernel)
theorem done_f4_6585_6699 : f4_6585_6699.accept 4 ⟨⟨76800000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6585_6636 done_f4_6642_6699 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
