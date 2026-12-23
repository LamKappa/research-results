import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_14330 : p5_14330.accept 5 ⟨⟨51200000000,53760000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14345 : p5_14345.accept 5 ⟨⟨53760000000,56320000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14330_14356 : f5_14330_14356.accept 5 ⟨⟨51200000000,56320000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_14330 done_p5_14345 (by decide +kernel)
theorem done_p5_14360 : p5_14360.accept 5 ⟨⟨51200000000,56320000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14330_14371 : f5_14330_14371.accept 5 ⟨⟨51200000000,56320000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14330_14356 done_p5_14360 (by decide +kernel)
theorem done_p5_14377 : p5_14377.accept 5 ⟨⟨56320000000,58880000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14392 : p5_14392.accept 5 ⟨⟨58880000000,61440000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14377_14403 : f5_14377_14403.accept 5 ⟨⟨56320000000,61440000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_14377 done_p5_14392 (by decide +kernel)
theorem done_p5_14407 : p5_14407.accept 5 ⟨⟨56320000000,61440000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14377_14424 : f5_14377_14424.accept 5 ⟨⟨56320000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14377_14403 done_p5_14407 (by decide +kernel)
theorem done_f5_14330_14424 : f5_14330_14424.accept 5 ⟨⟨51200000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14330_14371 done_f5_14377_14424 (by decide +kernel)
theorem done_p5_14430 : p5_14430.accept 5 ⟨⟨51200000000,56320000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14445 : p5_14445.accept 5 ⟨⟨51200000000,56320000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14430_14456 : f5_14430_14456.accept 5 ⟨⟨51200000000,56320000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14430 done_p5_14445 (by decide +kernel)
theorem done_p5_14461 : p5_14461.accept 5 ⟨⟨56320000000,61440000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14476 : p5_14476.accept 5 ⟨⟨56320000000,61440000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14461_14487 : f5_14461_14487.accept 5 ⟨⟨56320000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14461 done_p5_14476 (by decide +kernel)
theorem done_f5_14430_14487 : f5_14430_14487.accept 5 ⟨⟨51200000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14430_14456 done_f5_14461_14487 (by decide +kernel)
theorem done_f5_14330_14487 : f5_14330_14487.accept 5 ⟨⟨51200000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14330_14424 done_f5_14430_14487 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
