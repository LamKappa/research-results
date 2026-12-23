import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_6695 : p1_6695.accept 1 ⟨⟨51200000000,56320000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6718 : p1_6718.accept 1 ⟨⟨56320000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6695_6729 : f1_6695_6729.accept 1 ⟨⟨51200000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6695 done_p1_6718 (by decide +kernel)
theorem done_p1_6736 : p1_6736.accept 1 ⟨⟨51200000000,53760000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6756 : p1_6756.accept 1 ⟨⟨53760000000,56320000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6736_6764 : f1_6736_6764.accept 1 ⟨⟨51200000000,56320000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6736 done_p1_6756 (by decide +kernel)
theorem done_p1_6770 : p1_6770.accept 1 ⟨⟨51200000000,53760000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6792 : p1_6792.accept 1 ⟨⟨53760000000,56320000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6770_6801 : f1_6770_6801.accept 1 ⟨⟨51200000000,56320000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6770 done_p1_6792 (by decide +kernel)
theorem done_f1_6736_6801 : f1_6736_6801.accept 1 ⟨⟨51200000000,56320000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6736_6764 done_f1_6770_6801 (by decide +kernel)
theorem done_p1_6806 : p1_6806.accept 1 ⟨⟨56320000000,61440000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6820 : p1_6820.accept 1 ⟨⟨56320000000,58880000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6838 : p1_6838.accept 1 ⟨⟨58880000000,61440000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6820_6850 : f1_6820_6850.accept 1 ⟨⟨56320000000,61440000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6820 done_p1_6838 (by decide +kernel)
theorem done_f1_6806_6850 : f1_6806_6850.accept 1 ⟨⟨56320000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6806 done_f1_6820_6850 (by decide +kernel)
theorem done_f1_6736_6850 : f1_6736_6850.accept 1 ⟨⟨51200000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6736_6801 done_f1_6806_6850 (by decide +kernel)
theorem done_f1_6695_6850 : f1_6695_6850.accept 1 ⟨⟨51200000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6695_6729 done_f1_6736_6850 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
