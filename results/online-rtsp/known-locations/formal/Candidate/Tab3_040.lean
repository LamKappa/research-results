import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5132 : p3_5132.accept 3 ⟨⟨30720000000,35840000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5147 : p3_5147.accept 3 ⟨⟨30720000000,35840000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5132_5158 : f3_5132_5158.accept 3 ⟨⟨30720000000,35840000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5132 done_p3_5147 (by decide +kernel)
theorem done_p3_5163 : p3_5163.accept 3 ⟨⟨35840000000,40960000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5180 : p3_5180.accept 3 ⟨⟨35840000000,40960000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5163_5191 : f3_5163_5191.accept 3 ⟨⟨35840000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5163 done_p3_5180 (by decide +kernel)
theorem done_f3_5132_5191 : f3_5132_5191.accept 3 ⟨⟨30720000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5132_5158 done_f3_5163_5191 (by decide +kernel)
theorem done_p3_5197 : p3_5197.accept 3 ⟨⟨30720000000,35840000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5212 : p3_5212.accept 3 ⟨⟨30720000000,35840000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5197_5223 : f3_5197_5223.accept 3 ⟨⟨30720000000,35840000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5197 done_p3_5212 (by decide +kernel)
theorem done_p3_5228 : p3_5228.accept 3 ⟨⟨35840000000,40960000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5243 : p3_5243.accept 3 ⟨⟨35840000000,40960000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5228_5254 : f3_5228_5254.accept 3 ⟨⟨35840000000,40960000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5228 done_p3_5243 (by decide +kernel)
theorem done_f3_5197_5254 : f3_5197_5254.accept 3 ⟨⟨30720000000,40960000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5197_5223 done_f3_5228_5254 (by decide +kernel)
theorem done_f3_5132_5254 : f3_5132_5254.accept 3 ⟨⟨30720000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5132_5191 done_f3_5197_5254 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
