import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_11368 : p5_11368.accept 5 ⟨⟨51200000000,56320000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11384 : p5_11384.accept 5 ⟨⟨51200000000,56320000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11368_11400 : f5_11368_11400.accept 5 ⟨⟨51200000000,56320000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11368 done_p5_11384 (by decide +kernel)
theorem done_p5_11405 : p5_11405.accept 5 ⟨⟨56320000000,61440000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11420 : p5_11420.accept 5 ⟨⟨56320000000,61440000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11405_11431 : f5_11405_11431.accept 5 ⟨⟨56320000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11405 done_p5_11420 (by decide +kernel)
theorem done_f5_11368_11431 : f5_11368_11431.accept 5 ⟨⟨51200000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11368_11400 done_f5_11405_11431 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
