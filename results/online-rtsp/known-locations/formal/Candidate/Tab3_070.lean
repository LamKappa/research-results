import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_9020 : p3_9020.accept 3 ⟨⟨51200000000,53760000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9037 : p3_9037.accept 3 ⟨⟨51200000000,53760000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9020_9048 : f3_9020_9048.accept 3 ⟨⟨51200000000,53760000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9020 done_p3_9037 (by decide +kernel)
theorem done_p3_9053 : p3_9053.accept 3 ⟨⟨53760000000,56320000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9070 : p3_9070.accept 3 ⟨⟨53760000000,56320000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9053_9081 : f3_9053_9081.accept 3 ⟨⟨53760000000,56320000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9053 done_p3_9070 (by decide +kernel)
theorem done_f3_9020_9081 : f3_9020_9081.accept 3 ⟨⟨51200000000,56320000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9020_9048 done_f3_9053_9081 (by decide +kernel)
theorem done_p3_9087 : p3_9087.accept 3 ⟨⟨51200000000,53760000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9102 : p3_9102.accept 3 ⟨⟨51200000000,53760000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9087_9111 : f3_9087_9111.accept 3 ⟨⟨51200000000,53760000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9087 done_p3_9102 (by decide +kernel)
theorem done_p3_9116 : p3_9116.accept 3 ⟨⟨53760000000,56320000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9133 : p3_9133.accept 3 ⟨⟨53760000000,56320000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9116_9144 : f3_9116_9144.accept 3 ⟨⟨53760000000,56320000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9116 done_p3_9133 (by decide +kernel)
theorem done_f3_9087_9144 : f3_9087_9144.accept 3 ⟨⟨51200000000,56320000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9087_9111 done_f3_9116_9144 (by decide +kernel)
theorem done_f3_9020_9144 : f3_9020_9144.accept 3 ⟨⟨51200000000,56320000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9020_9081 done_f3_9087_9144 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
