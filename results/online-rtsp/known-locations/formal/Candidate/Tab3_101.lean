import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_13001 : p3_13001.accept 3 ⟨⟨51200000000,53760000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13020 : p3_13020.accept 3 ⟨⟨53760000000,56320000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13001_13029 : f3_13001_13029.accept 3 ⟨⟨51200000000,56320000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13001 done_p3_13020 (by decide +kernel)
theorem done_p3_13034 : p3_13034.accept 3 ⟨⟨51200000000,53760000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13049 : p3_13049.accept 3 ⟨⟨53760000000,56320000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13034_13060 : f3_13034_13060.accept 3 ⟨⟨51200000000,56320000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13034 done_p3_13049 (by decide +kernel)
theorem done_f3_13001_13060 : f3_13001_13060.accept 3 ⟨⟨51200000000,56320000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13001_13029 done_f3_13034_13060 (by decide +kernel)
theorem done_p3_13065 : p3_13065.accept 3 ⟨⟨56320000000,61440000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13084 : p3_13084.accept 3 ⟨⟨56320000000,61440000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13065_13095 : f3_13065_13095.accept 3 ⟨⟨56320000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13065 done_p3_13084 (by decide +kernel)
theorem done_f3_13001_13095 : f3_13001_13095.accept 3 ⟨⟨51200000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13001_13060 done_f3_13065_13095 (by decide +kernel)
theorem done_p3_13102 : p3_13102.accept 3 ⟨⟨51200000000,56320000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13126 : p3_13126.accept 3 ⟨⟨51200000000,56320000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13102_13149 : f3_13102_13149.accept 3 ⟨⟨51200000000,56320000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13102 done_p3_13126 (by decide +kernel)
theorem done_p3_13154 : p3_13154.accept 3 ⟨⟨56320000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13102_13176 : f3_13102_13176.accept 3 ⟨⟨51200000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13102_13149 done_p3_13154 (by decide +kernel)
theorem done_f3_13001_13176 : f3_13001_13176.accept 3 ⟨⟨51200000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13001_13095 done_f3_13102_13176 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
