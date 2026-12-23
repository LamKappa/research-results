import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4588 : p2_4588.accept 2 ⟨⟨117760000000,120320000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4613 : p2_4613.accept 2 ⟨⟨117760000000,120320000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4588_4617 : f2_4588_4617.accept 2 ⟨⟨117760000000,120320000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4588 done_p2_4613 (by decide +kernel)
theorem done_p2_4625 : p2_4625.accept 2 ⟨⟨120320000000,120960000000⟩,⟨25600000000,26880000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4648 : p2_4648.accept 2 ⟨⟨120960000000,121600000000⟩,⟨25600000000,26880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4625_4669 : f2_4625_4669.accept 2 ⟨⟨120320000000,121600000000⟩,⟨25600000000,26880000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4625 done_p2_4648 (by decide +kernel)
theorem done_p2_4670 : p2_4670.accept 2 ⟨⟨120320000000,121600000000⟩,⟨26880000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4625_4670 : f2_4625_4670.accept 2 ⟨⟨120320000000,121600000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4625_4669 done_p2_4670 (by decide +kernel)
theorem done_p2_4676 : p2_4676.accept 2 ⟨⟨121600000000,122240000000⟩,⟨25600000000,26240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4684 : p2_4684.accept 2 ⟨⟨121600000000,121920000000⟩,⟨26240000000,26880000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4697 : p2_4697.accept 2 ⟨⟨121920000000,122240000000⟩,⟨26240000000,26880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4684_4709 : f2_4684_4709.accept 2 ⟨⟨121600000000,122240000000⟩,⟨26240000000,26880000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4684 done_p2_4697 (by decide +kernel)
theorem done_f2_4676_4709 : f2_4676_4709.accept 2 ⟨⟨121600000000,122240000000⟩,⟨25600000000,26880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4676 done_f2_4684_4709 (by decide +kernel)
theorem done_p2_4713 : p2_4713.accept 2 ⟨⟨122240000000,122880000000⟩,⟨25600000000,26240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4725 : p2_4725.accept 2 ⟨⟨122240000000,122880000000⟩,⟨26240000000,26880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4713_4746 : f2_4713_4746.accept 2 ⟨⟨122240000000,122880000000⟩,⟨25600000000,26880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4713 done_p2_4725 (by decide +kernel)
theorem done_f2_4676_4746 : f2_4676_4746.accept 2 ⟨⟨121600000000,122880000000⟩,⟨25600000000,26880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4676_4709 done_f2_4713_4746 (by decide +kernel)
theorem done_p2_4747 : p2_4747.accept 2 ⟨⟨121600000000,122880000000⟩,⟨26880000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4676_4747 : f2_4676_4747.accept 2 ⟨⟨121600000000,122880000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4676_4746 done_p2_4747 (by decide +kernel)
theorem done_f2_4625_4747 : f2_4625_4747.accept 2 ⟨⟨120320000000,122880000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4625_4670 done_f2_4676_4747 (by decide +kernel)
theorem done_p2_4748 : p2_4748.accept 2 ⟨⟨120320000000,122880000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4625_4748 : f2_4625_4748.accept 2 ⟨⟨120320000000,122880000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4625_4747 done_p2_4748 (by decide +kernel)
theorem done_f2_4588_4748 : f2_4588_4748.accept 2 ⟨⟨117760000000,122880000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4588_4617 done_f2_4625_4748 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
