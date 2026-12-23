import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3171 : p2_3171.accept 2 ⟨⟨40960000000,51200000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3182 : p2_3182.accept 2 ⟨⟨51200000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3209 : p2_3209.accept 2 ⟨⟨51200000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3182_3226 : f2_3182_3226.accept 2 ⟨⟨51200000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3182 done_p2_3209 (by decide +kernel)
theorem done_f2_3171_3226 : f2_3171_3226.accept 2 ⟨⟨40960000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3171 done_f2_3182_3226 (by decide +kernel)
theorem done_p2_3232 : p2_3232.accept 2 ⟨⟨40960000000,51200000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3243 : p2_3243.accept 2 ⟨⟨51200000000,61440000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3258 : p2_3258.accept 2 ⟨⟨51200000000,61440000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3243_3271 : f2_3243_3271.accept 2 ⟨⟨51200000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3243 done_p2_3258 (by decide +kernel)
theorem done_f2_3232_3271 : f2_3232_3271.accept 2 ⟨⟨40960000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3232 done_f2_3243_3271 (by decide +kernel)
theorem done_f2_3171_3271 : f2_3171_3271.accept 2 ⟨⟨40960000000,61440000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3171_3226 done_f2_3232_3271 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
