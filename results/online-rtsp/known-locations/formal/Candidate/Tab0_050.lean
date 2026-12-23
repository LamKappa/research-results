import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6056 : p0_6056.accept 0 ⟨⟨51200000000,53760000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6079 : p0_6079.accept 0 ⟨⟨53760000000,56320000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6056_6086 : f0_6056_6086.accept 0 ⟨⟨51200000000,56320000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6056 done_p0_6079 (by decide +kernel)
theorem done_p0_6091 : p0_6091.accept 0 ⟨⟨51200000000,56320000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6056_6105 : f0_6056_6105.accept 0 ⟨⟨51200000000,56320000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6056_6086 done_p0_6091 (by decide +kernel)
theorem done_p0_6110 : p0_6110.accept 0 ⟨⟨56320000000,61440000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6128 : p0_6128.accept 0 ⟨⟨56320000000,61440000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6110_6140 : f0_6110_6140.accept 0 ⟨⟨56320000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6110 done_p0_6128 (by decide +kernel)
theorem done_f0_6056_6140 : f0_6056_6140.accept 0 ⟨⟨51200000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6056_6105 done_f0_6110_6140 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
