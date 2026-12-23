import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_6427 : p5_6427.accept 5 ⟨⟨30720000000,33280000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6442 : p5_6442.accept 5 ⟨⟨30720000000,33280000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6427_6453 : f5_6427_6453.accept 5 ⟨⟨30720000000,33280000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6427 done_p5_6442 (by decide +kernel)
theorem done_p5_6458 : p5_6458.accept 5 ⟨⟨33280000000,35840000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6473 : p5_6473.accept 5 ⟨⟨33280000000,35840000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6458_6484 : f5_6458_6484.accept 5 ⟨⟨33280000000,35840000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6458 done_p5_6473 (by decide +kernel)
theorem done_f5_6427_6484 : f5_6427_6484.accept 5 ⟨⟨30720000000,35840000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6427_6453 done_f5_6458_6484 (by decide +kernel)
theorem done_p5_6490 : p5_6490.accept 5 ⟨⟨30720000000,33280000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6505 : p5_6505.accept 5 ⟨⟨30720000000,33280000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6490_6516 : f5_6490_6516.accept 5 ⟨⟨30720000000,33280000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6490 done_p5_6505 (by decide +kernel)
theorem done_p5_6521 : p5_6521.accept 5 ⟨⟨33280000000,35840000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6536 : p5_6536.accept 5 ⟨⟨33280000000,35840000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6521_6547 : f5_6521_6547.accept 5 ⟨⟨33280000000,35840000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6521 done_p5_6536 (by decide +kernel)
theorem done_f5_6490_6547 : f5_6490_6547.accept 5 ⟨⟨30720000000,35840000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6490_6516 done_f5_6521_6547 (by decide +kernel)
theorem done_f5_6427_6547 : f5_6427_6547.accept 5 ⟨⟨30720000000,35840000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_6427_6484 done_f5_6490_6547 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
