import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_11251 : p5_11251.accept 5 ⟨⟨46080000000,48640000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11266 : p5_11266.accept 5 ⟨⟨46080000000,48640000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11251_11277 : f5_11251_11277.accept 5 ⟨⟨46080000000,48640000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11251 done_p5_11266 (by decide +kernel)
theorem done_p5_11281 : p5_11281.accept 5 ⟨⟨48640000000,51200000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11251_11298 : f5_11251_11298.accept 5 ⟨⟨46080000000,51200000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11251_11277 done_p5_11281 (by decide +kernel)
theorem done_p5_11304 : p5_11304.accept 5 ⟨⟨46080000000,48640000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11319 : p5_11319.accept 5 ⟨⟨46080000000,48640000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11304_11330 : f5_11304_11330.accept 5 ⟨⟨46080000000,48640000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11304 done_p5_11319 (by decide +kernel)
theorem done_p5_11335 : p5_11335.accept 5 ⟨⟨48640000000,51200000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11350 : p5_11350.accept 5 ⟨⟨48640000000,51200000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11335_11361 : f5_11335_11361.accept 5 ⟨⟨48640000000,51200000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11335 done_p5_11350 (by decide +kernel)
theorem done_f5_11304_11361 : f5_11304_11361.accept 5 ⟨⟨46080000000,51200000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11304_11330 done_f5_11335_11361 (by decide +kernel)
theorem done_f5_11251_11361 : f5_11251_11361.accept 5 ⟨⟨46080000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_11251_11298 done_f5_11304_11361 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
