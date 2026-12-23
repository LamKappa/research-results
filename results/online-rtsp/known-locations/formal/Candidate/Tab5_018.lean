import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_2254 : p5_2254.accept 5 ⟨⟨10240000000,12800000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2263 : p5_2263.accept 5 ⟨⟨12800000000,15360000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2278 : p5_2278.accept 5 ⟨⟨12800000000,15360000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2263_2289 : f5_2263_2289.accept 5 ⟨⟨12800000000,15360000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2263 done_p5_2278 (by decide +kernel)
theorem done_f5_2254_2289 : f5_2254_2289.accept 5 ⟨⟨10240000000,15360000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_2254 done_f5_2263_2289 (by decide +kernel)
theorem done_p5_2293 : p5_2293.accept 5 ⟨⟨10240000000,12800000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2302 : p5_2302.accept 5 ⟨⟨12800000000,15360000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2317 : p5_2317.accept 5 ⟨⟨12800000000,15360000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2302_2328 : f5_2302_2328.accept 5 ⟨⟨12800000000,15360000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2302 done_p5_2317 (by decide +kernel)
theorem done_f5_2293_2328 : f5_2293_2328.accept 5 ⟨⟨10240000000,15360000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_2293 done_f5_2302_2328 (by decide +kernel)
theorem done_f5_2254_2328 : f5_2254_2328.accept 5 ⟨⟨10240000000,15360000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2254_2289 done_f5_2293_2328 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
