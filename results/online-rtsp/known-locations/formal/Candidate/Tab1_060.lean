import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7241 : p1_7241.accept 1 ⟨⟨51200000000,53760000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7254 : p1_7254.accept 1 ⟨⟨53760000000,56320000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7241_7265 : f1_7241_7265.accept 1 ⟨⟨51200000000,56320000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7241 done_p1_7254 (by decide +kernel)
theorem done_p1_7269 : p1_7269.accept 1 ⟨⟨51200000000,56320000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7241_7288 : f1_7241_7288.accept 1 ⟨⟨51200000000,56320000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_7241_7265 done_p1_7269 (by decide +kernel)
theorem done_p1_7295 : p1_7295.accept 1 ⟨⟨56320000000,58880000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7318 : p1_7318.accept 1 ⟨⟨58880000000,61440000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7333 : p1_7333.accept 1 ⟨⟨58880000000,61440000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7318_7344 : f1_7318_7344.accept 1 ⟨⟨58880000000,61440000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7318 done_p1_7333 (by decide +kernel)
theorem done_f1_7295_7344 : f1_7295_7344.accept 1 ⟨⟨56320000000,61440000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7295 done_f1_7318_7344 (by decide +kernel)
theorem done_p1_7349 : p1_7349.accept 1 ⟨⟨56320000000,58880000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7366 : p1_7366.accept 1 ⟨⟨58880000000,61440000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7349_7379 : f1_7349_7379.accept 1 ⟨⟨56320000000,61440000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7349 done_p1_7366 (by decide +kernel)
theorem done_f1_7295_7379 : f1_7295_7379.accept 1 ⟨⟨56320000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_7295_7344 done_f1_7349_7379 (by decide +kernel)
theorem done_f1_7241_7379 : f1_7241_7379.accept 1 ⟨⟨51200000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7241_7288 done_f1_7295_7379 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
