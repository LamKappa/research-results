import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6261 : p0_6261.accept 0 ⟨⟨51200000000,56320000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6276 : p0_6276.accept 0 ⟨⟨51200000000,56320000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6261_6287 : f0_6261_6287.accept 0 ⟨⟨51200000000,56320000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6261 done_p0_6276 (by decide +kernel)
theorem done_p0_6293 : p0_6293.accept 0 ⟨⟨56320000000,61440000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6309 : p0_6309.accept 0 ⟨⟨56320000000,61440000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6293_6320 : f0_6293_6320.accept 0 ⟨⟨56320000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6293 done_p0_6309 (by decide +kernel)
theorem done_f0_6261_6320 : f0_6261_6320.accept 0 ⟨⟨51200000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6261_6287 done_f0_6293_6320 (by decide +kernel)
theorem done_p0_6326 : p0_6326.accept 0 ⟨⟨51200000000,56320000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6341 : p0_6341.accept 0 ⟨⟨51200000000,56320000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6326_6352 : f0_6326_6352.accept 0 ⟨⟨51200000000,56320000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6326 done_p0_6341 (by decide +kernel)
theorem done_p0_6357 : p0_6357.accept 0 ⟨⟨56320000000,61440000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6372 : p0_6372.accept 0 ⟨⟨56320000000,61440000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6357_6383 : f0_6357_6383.accept 0 ⟨⟨56320000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6357 done_p0_6372 (by decide +kernel)
theorem done_f0_6326_6383 : f0_6326_6383.accept 0 ⟨⟨51200000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6326_6352 done_f0_6357_6383 (by decide +kernel)
theorem done_f0_6261_6383 : f0_6261_6383.accept 0 ⟨⟨51200000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6261_6320 done_f0_6326_6383 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
