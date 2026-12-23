import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4211 : p1_4211.accept 1 ⟨⟨30720000000,35840000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4232 : p1_4232.accept 1 ⟨⟨30720000000,35840000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4211_4243 : f1_4211_4243.accept 1 ⟨⟨30720000000,35840000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4211 done_p1_4232 (by decide +kernel)
theorem done_p1_4250 : p1_4250.accept 1 ⟨⟨35840000000,38400000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4265 : p1_4265.accept 1 ⟨⟨38400000000,40960000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4250_4273 : f1_4250_4273.accept 1 ⟨⟨35840000000,40960000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_4250 done_p1_4265 (by decide +kernel)
theorem done_p1_4278 : p1_4278.accept 1 ⟨⟨35840000000,40960000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4250_4298 : f1_4250_4298.accept 1 ⟨⟨35840000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4250_4273 done_p1_4278 (by decide +kernel)
theorem done_f1_4211_4298 : f1_4211_4298.accept 1 ⟨⟨30720000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4211_4243 done_f1_4250_4298 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
