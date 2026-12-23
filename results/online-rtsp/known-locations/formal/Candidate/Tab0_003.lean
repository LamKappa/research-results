import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_347 : p0_347.accept 0 ⟨⟨5120000000,10240000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_366 : p0_366.accept 0 ⟨⟨5120000000,10240000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_347_378 : f0_347_378.accept 0 ⟨⟨5120000000,10240000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_347 done_p0_366 (by decide +kernel)
theorem done_p0_382 : p0_382.accept 0 ⟨⟨5120000000,10240000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_347_393 : f0_347_393.accept 0 ⟨⟨5120000000,10240000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_347_378 done_p0_382 (by decide +kernel)
theorem done_p0_398 : p0_398.accept 0 ⟨⟨5120000000,10240000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_413 : p0_413.accept 0 ⟨⟨5120000000,10240000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_398_424 : f0_398_424.accept 0 ⟨⟨5120000000,10240000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_398 done_p0_413 (by decide +kernel)
theorem done_f0_347_424 : f0_347_424.accept 0 ⟨⟨5120000000,10240000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_347_393 done_f0_398_424 (by decide +kernel)
theorem done_p0_430 : p0_430.accept 0 ⟨⟨5120000000,10240000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_445 : p0_445.accept 0 ⟨⟨5120000000,10240000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_430_456 : f0_430_456.accept 0 ⟨⟨5120000000,10240000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_430 done_p0_445 (by decide +kernel)
theorem done_p0_461 : p0_461.accept 0 ⟨⟨5120000000,10240000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_476 : p0_476.accept 0 ⟨⟨5120000000,10240000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_461_487 : f0_461_487.accept 0 ⟨⟨5120000000,10240000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_461 done_p0_476 (by decide +kernel)
theorem done_f0_430_487 : f0_430_487.accept 0 ⟨⟨5120000000,10240000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_430_456 done_f0_461_487 (by decide +kernel)
theorem done_f0_347_487 : f0_347_487.accept 0 ⟨⟨5120000000,10240000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_347_424 done_f0_430_487 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
