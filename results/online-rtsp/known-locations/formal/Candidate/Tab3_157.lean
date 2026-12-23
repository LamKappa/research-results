import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20024 : p3_20024.accept 3 ⟨⟨133120000000,138240000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20051 : p3_20051.accept 3 ⟨⟨133120000000,138240000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20024_20071 : f3_20024_20071.accept 3 ⟨⟨133120000000,138240000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20024 done_p3_20051 (by decide +kernel)
theorem done_p3_20078 : p3_20078.accept 3 ⟨⟨138240000000,143360000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20095 : p3_20095.accept 3 ⟨⟨138240000000,143360000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20078_20106 : f3_20078_20106.accept 3 ⟨⟨138240000000,143360000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20078 done_p3_20095 (by decide +kernel)
theorem done_f3_20024_20106 : f3_20024_20106.accept 3 ⟨⟨133120000000,143360000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20024_20071 done_f3_20078_20106 (by decide +kernel)
theorem done_p3_20112 : p3_20112.accept 3 ⟨⟨133120000000,138240000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20127 : p3_20127.accept 3 ⟨⟨133120000000,138240000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20112_20138 : f3_20112_20138.accept 3 ⟨⟨133120000000,138240000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20112 done_p3_20127 (by decide +kernel)
theorem done_p3_20143 : p3_20143.accept 3 ⟨⟨138240000000,143360000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20157 : p3_20157.accept 3 ⟨⟨138240000000,143360000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20143_20167 : f3_20143_20167.accept 3 ⟨⟨138240000000,143360000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20143 done_p3_20157 (by decide +kernel)
theorem done_f3_20112_20167 : f3_20112_20167.accept 3 ⟨⟨133120000000,143360000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20112_20138 done_f3_20143_20167 (by decide +kernel)
theorem done_f3_20024_20167 : f3_20024_20167.accept 3 ⟨⟨133120000000,143360000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20024_20106 done_f3_20112_20167 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
