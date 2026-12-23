import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_11438 : p5_11438.accept 5 ⟨⟨51200000000,53760000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11455 : p5_11455.accept 5 ⟨⟨53760000000,56320000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11438_11466 : f5_11438_11466.accept 5 ⟨⟨51200000000,56320000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_11438 done_p5_11455 (by decide +kernel)
theorem done_p5_11472 : p5_11472.accept 5 ⟨⟨51200000000,53760000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11487 : p5_11487.accept 5 ⟨⟨51200000000,53760000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11472_11498 : f5_11472_11498.accept 5 ⟨⟨51200000000,53760000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11472 done_p5_11487 (by decide +kernel)
theorem done_p5_11502 : p5_11502.accept 5 ⟨⟨53760000000,56320000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11472_11513 : f5_11472_11513.accept 5 ⟨⟨51200000000,56320000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11472_11498 done_p5_11502 (by decide +kernel)
theorem done_f5_11438_11513 : f5_11438_11513.accept 5 ⟨⟨51200000000,56320000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_11438_11466 done_f5_11472_11513 (by decide +kernel)
theorem done_p5_11518 : p5_11518.accept 5 ⟨⟨56320000000,61440000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11536 : p5_11536.accept 5 ⟨⟨56320000000,61440000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11518_11558 : f5_11518_11558.accept 5 ⟨⟨56320000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11518 done_p5_11536 (by decide +kernel)
theorem done_f5_11438_11558 : f5_11438_11558.accept 5 ⟨⟨51200000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11438_11513 done_f5_11518_11558 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
