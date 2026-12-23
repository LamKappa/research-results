import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_2335 : p5_2335.accept 5 ⟨⟨15360000000,17920000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2350 : p5_2350.accept 5 ⟨⟨15360000000,17920000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2335_2361 : f5_2335_2361.accept 5 ⟨⟨15360000000,17920000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2335 done_p5_2350 (by decide +kernel)
theorem done_p5_2366 : p5_2366.accept 5 ⟨⟨17920000000,20480000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2381 : p5_2381.accept 5 ⟨⟨17920000000,20480000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2366_2392 : f5_2366_2392.accept 5 ⟨⟨17920000000,20480000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2366 done_p5_2381 (by decide +kernel)
theorem done_f5_2335_2392 : f5_2335_2392.accept 5 ⟨⟨15360000000,20480000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2335_2361 done_f5_2366_2392 (by decide +kernel)
theorem done_p5_2398 : p5_2398.accept 5 ⟨⟨15360000000,17920000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2413 : p5_2413.accept 5 ⟨⟨15360000000,17920000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2398_2424 : f5_2398_2424.accept 5 ⟨⟨15360000000,17920000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2398 done_p5_2413 (by decide +kernel)
theorem done_p5_2429 : p5_2429.accept 5 ⟨⟨17920000000,20480000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2444 : p5_2444.accept 5 ⟨⟨17920000000,20480000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2429_2455 : f5_2429_2455.accept 5 ⟨⟨17920000000,20480000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2429 done_p5_2444 (by decide +kernel)
theorem done_f5_2398_2455 : f5_2398_2455.accept 5 ⟨⟨15360000000,20480000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2398_2424 done_f5_2429_2455 (by decide +kernel)
theorem done_f5_2335_2455 : f5_2335_2455.accept 5 ⟨⟨15360000000,20480000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2335_2392 done_f5_2398_2455 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
