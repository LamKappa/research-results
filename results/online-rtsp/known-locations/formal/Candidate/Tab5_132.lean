import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_16916 : p5_16916.accept 5 ⟨⟨51200000000,56320000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16931 : p5_16931.accept 5 ⟨⟨51200000000,56320000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16916_16942 : f5_16916_16942.accept 5 ⟨⟨51200000000,56320000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16916 done_p5_16931 (by decide +kernel)
theorem done_p5_16947 : p5_16947.accept 5 ⟨⟨56320000000,61440000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16962 : p5_16962.accept 5 ⟨⟨56320000000,61440000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16947_16973 : f5_16947_16973.accept 5 ⟨⟨56320000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16947 done_p5_16962 (by decide +kernel)
theorem done_f5_16916_16973 : f5_16916_16973.accept 5 ⟨⟨51200000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16916_16942 done_f5_16947_16973 (by decide +kernel)
theorem done_p5_16979 : p5_16979.accept 5 ⟨⟨51200000000,56320000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16994 : p5_16994.accept 5 ⟨⟨51200000000,56320000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16979_17005 : f5_16979_17005.accept 5 ⟨⟨51200000000,56320000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16979 done_p5_16994 (by decide +kernel)
theorem done_p5_17010 : p5_17010.accept 5 ⟨⟨56320000000,61440000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17025 : p5_17025.accept 5 ⟨⟨56320000000,61440000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17010_17036 : f5_17010_17036.accept 5 ⟨⟨56320000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17010 done_p5_17025 (by decide +kernel)
theorem done_f5_16979_17036 : f5_16979_17036.accept 5 ⟨⟨51200000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16979_17005 done_f5_17010_17036 (by decide +kernel)
theorem done_f5_16916_17036 : f5_16916_17036.accept 5 ⟨⟨51200000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_16916_16973 done_f5_16979_17036 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
