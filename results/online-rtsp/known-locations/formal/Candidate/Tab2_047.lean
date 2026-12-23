import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5215 : p2_5215.accept 2 ⟨⟨81920000000,87040000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5222 : p2_5222.accept 2 ⟨⟨87040000000,92160000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5233 : p2_5233.accept 2 ⟨⟨87040000000,92160000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5222_5254 : f2_5222_5254.accept 2 ⟨⟨87040000000,92160000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5222 done_p2_5233 (by decide +kernel)
theorem done_f2_5215_5254 : f2_5215_5254.accept 2 ⟨⟨81920000000,92160000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5215 done_f2_5222_5254 (by decide +kernel)
theorem done_p2_5257 : p2_5257.accept 2 ⟨⟨81920000000,92160000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5215_5263 : f2_5215_5263.accept 2 ⟨⟨81920000000,92160000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5215_5254 done_p2_5257 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
