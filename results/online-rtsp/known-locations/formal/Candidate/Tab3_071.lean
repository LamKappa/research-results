import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_9151 : p3_9151.accept 3 ⟨⟨56320000000,58880000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9178 : p3_9178.accept 3 ⟨⟨58880000000,61440000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9151_9200 : f3_9151_9200.accept 3 ⟨⟨56320000000,61440000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9151 done_p3_9178 (by decide +kernel)
theorem done_p3_9206 : p3_9206.accept 3 ⟨⟨56320000000,58880000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9226 : p3_9226.accept 3 ⟨⟨58880000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9206_9241 : f3_9206_9241.accept 3 ⟨⟨56320000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9206 done_p3_9226 (by decide +kernel)
theorem done_f3_9151_9241 : f3_9151_9241.accept 3 ⟨⟨56320000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9151_9200 done_f3_9206_9241 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
