import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_3335 : p0_3335.accept 0 ⟨⟨30720000000,35840000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3356 : p0_3356.accept 0 ⟨⟨30720000000,35840000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3335_3367 : f0_3335_3367.accept 0 ⟨⟨30720000000,35840000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3335 done_p0_3356 (by decide +kernel)
theorem done_p0_3373 : p0_3373.accept 0 ⟨⟨35840000000,38400000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3388 : p0_3388.accept 0 ⟨⟨38400000000,40960000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3373_3399 : f0_3373_3399.accept 0 ⟨⟨35840000000,40960000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3373 done_p0_3388 (by decide +kernel)
theorem done_p0_3403 : p0_3403.accept 0 ⟨⟨35840000000,40960000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3373_3416 : f0_3373_3416.accept 0 ⟨⟨35840000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3373_3399 done_p0_3403 (by decide +kernel)
theorem done_f0_3335_3416 : f0_3335_3416.accept 0 ⟨⟨30720000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3335_3367 done_f0_3373_3416 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
