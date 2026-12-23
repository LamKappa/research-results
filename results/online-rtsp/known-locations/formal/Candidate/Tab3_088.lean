import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_11372 : p3_11372.accept 3 ⟨⟨51200000000,56320000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11387 : p3_11387.accept 3 ⟨⟨51200000000,56320000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11372_11400 : f3_11372_11400.accept 3 ⟨⟨51200000000,56320000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11372 done_p3_11387 (by decide +kernel)
theorem done_p3_11406 : p3_11406.accept 3 ⟨⟨56320000000,58880000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11418 : p3_11418.accept 3 ⟨⟨58880000000,61440000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11406_11432 : f3_11406_11432.accept 3 ⟨⟨56320000000,61440000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11406 done_p3_11418 (by decide +kernel)
theorem done_p3_11436 : p3_11436.accept 3 ⟨⟨56320000000,61440000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11406_11455 : f3_11406_11455.accept 3 ⟨⟨56320000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11406_11432 done_p3_11436 (by decide +kernel)
theorem done_f3_11372_11455 : f3_11372_11455.accept 3 ⟨⟨51200000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11372_11400 done_f3_11406_11455 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
