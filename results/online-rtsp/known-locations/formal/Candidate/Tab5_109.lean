import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_13877 : p5_13877.accept 5 ⟨⟨56320000000,58880000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13892 : p5_13892.accept 5 ⟨⟨56320000000,58880000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13877_13903 : f5_13877_13903.accept 5 ⟨⟨56320000000,58880000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13877 done_p5_13892 (by decide +kernel)
theorem done_p5_13908 : p5_13908.accept 5 ⟨⟨58880000000,61440000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13923 : p5_13923.accept 5 ⟨⟨58880000000,61440000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13908_13934 : f5_13908_13934.accept 5 ⟨⟨58880000000,61440000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13908 done_p5_13923 (by decide +kernel)
theorem done_f5_13877_13934 : f5_13877_13934.accept 5 ⟨⟨56320000000,61440000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13877_13903 done_f5_13908_13934 (by decide +kernel)
theorem done_p5_13940 : p5_13940.accept 5 ⟨⟨56320000000,58880000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13955 : p5_13955.accept 5 ⟨⟨56320000000,58880000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13940_13966 : f5_13940_13966.accept 5 ⟨⟨56320000000,58880000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13940 done_p5_13955 (by decide +kernel)
theorem done_p5_13971 : p5_13971.accept 5 ⟨⟨58880000000,61440000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13986 : p5_13986.accept 5 ⟨⟨58880000000,61440000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13971_13997 : f5_13971_13997.accept 5 ⟨⟨58880000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13971 done_p5_13986 (by decide +kernel)
theorem done_f5_13940_13997 : f5_13940_13997.accept 5 ⟨⟨56320000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13940_13966 done_f5_13971_13997 (by decide +kernel)
theorem done_f5_13877_13997 : f5_13877_13997.accept 5 ⟨⟨56320000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_13877_13934 done_f5_13940_13997 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
