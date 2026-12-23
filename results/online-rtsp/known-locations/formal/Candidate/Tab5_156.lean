import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_19942 : p5_19942.accept 5 ⟨⟨81920000000,87040000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19953 : p5_19953.accept 5 ⟨⟨81920000000,87040000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19942_19971 : f5_19942_19971.accept 5 ⟨⟨81920000000,87040000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19942 done_p5_19953 (by decide +kernel)
theorem done_p5_19975 : p5_19975.accept 5 ⟨⟨87040000000,92160000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19984 : p5_19984.accept 5 ⟨⟨87040000000,92160000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19975_20000 : f5_19975_20000.accept 5 ⟨⟨87040000000,92160000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19975 done_p5_19984 (by decide +kernel)
theorem done_f5_19942_20000 : f5_19942_20000.accept 5 ⟨⟨81920000000,92160000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19942_19971 done_f5_19975_20000 (by decide +kernel)
theorem done_p5_20006 : p5_20006.accept 5 ⟨⟨81920000000,87040000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20021 : p5_20021.accept 5 ⟨⟨81920000000,87040000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20006_20032 : f5_20006_20032.accept 5 ⟨⟨81920000000,87040000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20006 done_p5_20021 (by decide +kernel)
theorem done_p5_20037 : p5_20037.accept 5 ⟨⟨87040000000,92160000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20052 : p5_20052.accept 5 ⟨⟨87040000000,92160000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20037_20063 : f5_20037_20063.accept 5 ⟨⟨87040000000,92160000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20037 done_p5_20052 (by decide +kernel)
theorem done_f5_20006_20063 : f5_20006_20063.accept 5 ⟨⟨81920000000,92160000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20006_20032 done_f5_20037_20063 (by decide +kernel)
theorem done_f5_19942_20063 : f5_19942_20063.accept 5 ⟨⟨81920000000,92160000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19942_20000 done_f5_20006_20063 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
