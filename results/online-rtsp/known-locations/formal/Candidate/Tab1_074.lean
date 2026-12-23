import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9012 : p1_9012.accept 1 ⟨⟨71680000000,74240000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9034 : p1_9034.accept 1 ⟨⟨71680000000,74240000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9012_9045 : f1_9012_9045.accept 1 ⟨⟨71680000000,74240000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9012 done_p1_9034 (by decide +kernel)
theorem done_p1_9051 : p1_9051.accept 1 ⟨⟨74240000000,75520000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9066 : p1_9066.accept 1 ⟨⟨75520000000,76800000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9051_9077 : f1_9051_9077.accept 1 ⟨⟨74240000000,76800000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9051 done_p1_9066 (by decide +kernel)
theorem done_p1_9081 : p1_9081.accept 1 ⟨⟨74240000000,76800000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9051_9092 : f1_9051_9092.accept 1 ⟨⟨74240000000,76800000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9051_9077 done_p1_9081 (by decide +kernel)
theorem done_f1_9012_9092 : f1_9012_9092.accept 1 ⟨⟨71680000000,76800000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9012_9045 done_f1_9051_9092 (by decide +kernel)
theorem done_p1_9098 : p1_9098.accept 1 ⟨⟨71680000000,74240000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9119 : p1_9119.accept 1 ⟨⟨74240000000,76800000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9098_9133 : f1_9098_9133.accept 1 ⟨⟨71680000000,76800000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9098 done_p1_9119 (by decide +kernel)
theorem done_f1_9012_9133 : f1_9012_9133.accept 1 ⟨⟨71680000000,76800000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9012_9092 done_f1_9098_9133 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
