import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_21163 : p4_21163.accept 4 ⟨⟨133120000000,138240000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21178 : p4_21178.accept 4 ⟨⟨133120000000,138240000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21163_21187 : f4_21163_21187.accept 4 ⟨⟨133120000000,138240000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21163 done_p4_21178 (by decide +kernel)
theorem done_p4_21192 : p4_21192.accept 4 ⟨⟨138240000000,143360000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21163_21210 : f4_21163_21210.accept 4 ⟨⟨133120000000,143360000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21163_21187 done_p4_21192 (by decide +kernel)
theorem done_p4_21216 : p4_21216.accept 4 ⟨⟨133120000000,138240000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21231 : p4_21231.accept 4 ⟨⟨133120000000,138240000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21216_21246 : f4_21216_21246.accept 4 ⟨⟨133120000000,138240000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21216 done_p4_21231 (by decide +kernel)
theorem done_p4_21251 : p4_21251.accept 4 ⟨⟨138240000000,143360000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21216_21269 : f4_21216_21269.accept 4 ⟨⟨133120000000,143360000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21216_21246 done_p4_21251 (by decide +kernel)
theorem done_f4_21163_21269 : f4_21163_21269.accept 4 ⟨⟨133120000000,143360000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_21163_21210 done_f4_21216_21269 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
