import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_5347 : p4_5347.accept 4 ⟨⟨51200000000,56320000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5370 : p4_5370.accept 4 ⟨⟨51200000000,56320000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5347_5393 : f4_5347_5393.accept 4 ⟨⟨51200000000,56320000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5347 done_p4_5370 (by decide +kernel)
theorem done_p4_5399 : p4_5399.accept 4 ⟨⟨56320000000,58880000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5415 : p4_5415.accept 4 ⟨⟨58880000000,61440000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5399_5437 : f4_5399_5437.accept 4 ⟨⟨56320000000,61440000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5399 done_p4_5415 (by decide +kernel)
theorem done_p4_5442 : p4_5442.accept 4 ⟨⟨56320000000,58880000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5457 : p4_5457.accept 4 ⟨⟨58880000000,61440000000⟩,⟨128000000000,130560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5471 : p4_5471.accept 4 ⟨⟨58880000000,61440000000⟩,⟨130560000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5457_5482 : f4_5457_5482.accept 4 ⟨⟨58880000000,61440000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5457 done_p4_5471 (by decide +kernel)
theorem done_f4_5442_5482 : f4_5442_5482.accept 4 ⟨⟨56320000000,61440000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5442 done_f4_5457_5482 (by decide +kernel)
theorem done_f4_5399_5482 : f4_5399_5482.accept 4 ⟨⟨56320000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_5399_5437 done_f4_5442_5482 (by decide +kernel)
theorem done_f4_5347_5482 : f4_5347_5482.accept 4 ⟨⟨51200000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5347_5393 done_f4_5399_5482 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
