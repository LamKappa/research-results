import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_11269 : p3_11269.accept 3 ⟨⟨51200000000,56320000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11294 : p3_11294.accept 3 ⟨⟨51200000000,56320000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11269_11311 : f3_11269_11311.accept 3 ⟨⟨51200000000,56320000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11269 done_p3_11294 (by decide +kernel)
theorem done_p3_11317 : p3_11317.accept 3 ⟨⟨56320000000,61440000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11344 : p3_11344.accept 3 ⟨⟨56320000000,61440000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11317_11366 : f3_11317_11366.accept 3 ⟨⟨56320000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11317 done_p3_11344 (by decide +kernel)
theorem done_f3_11269_11366 : f3_11269_11366.accept 3 ⟨⟨51200000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11269_11311 done_f3_11317_11366 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
