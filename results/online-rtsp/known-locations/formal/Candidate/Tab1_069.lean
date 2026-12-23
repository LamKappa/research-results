import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_8385 : p1_8385.accept 1 ⟨⟨51200000000,56320000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8412 : p1_8412.accept 1 ⟨⟨51200000000,53760000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8422 : p1_8422.accept 1 ⟨⟨53760000000,56320000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8412_8446 : f1_8412_8446.accept 1 ⟨⟨51200000000,56320000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8412 done_p1_8422 (by decide +kernel)
theorem done_f1_8385_8446 : f1_8385_8446.accept 1 ⟨⟨51200000000,56320000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8385 done_f1_8412_8446 (by decide +kernel)
theorem done_p1_8451 : p1_8451.accept 1 ⟨⟨56320000000,61440000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8477 : p1_8477.accept 1 ⟨⟨56320000000,58880000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8504 : p1_8504.accept 1 ⟨⟨58880000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8477_8519 : f1_8477_8519.accept 1 ⟨⟨56320000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8477 done_p1_8504 (by decide +kernel)
theorem done_f1_8451_8519 : f1_8451_8519.accept 1 ⟨⟨56320000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8451 done_f1_8477_8519 (by decide +kernel)
theorem done_f1_8385_8519 : f1_8385_8519.accept 1 ⟨⟨51200000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8385_8446 done_f1_8451_8519 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
