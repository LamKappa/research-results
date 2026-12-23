import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_16104 : p4_16104.accept 4 ⟨⟨81920000000,87040000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16129 : p4_16129.accept 4 ⟨⟨81920000000,87040000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16104_16152 : f4_16104_16152.accept 4 ⟨⟨81920000000,87040000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16104 done_p4_16129 (by decide +kernel)
theorem done_p4_16157 : p4_16157.accept 4 ⟨⟨87040000000,92160000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16183 : p4_16183.accept 4 ⟨⟨87040000000,92160000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16157_16203 : f4_16157_16203.accept 4 ⟨⟨87040000000,92160000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16157 done_p4_16183 (by decide +kernel)
theorem done_f4_16104_16203 : f4_16104_16203.accept 4 ⟨⟨81920000000,92160000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16104_16152 done_f4_16157_16203 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
