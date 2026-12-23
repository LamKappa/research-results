import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_355 : p1_355.accept 1 ⟨⟨5120000000,10240000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_374 : p1_374.accept 1 ⟨⟨5120000000,10240000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_355_390 : f1_355_390.accept 1 ⟨⟨5120000000,10240000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_355 done_p1_374 (by decide +kernel)
theorem done_p1_394 : p1_394.accept 1 ⟨⟨5120000000,10240000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_413 : p1_413.accept 1 ⟨⟨5120000000,10240000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_394_429 : f1_394_429.accept 1 ⟨⟨5120000000,10240000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_394 done_p1_413 (by decide +kernel)
theorem done_f1_355_429 : f1_355_429.accept 1 ⟨⟨5120000000,10240000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_355_390 done_f1_394_429 (by decide +kernel)
theorem done_p1_434 : p1_434.accept 1 ⟨⟨5120000000,10240000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_453 : p1_453.accept 1 ⟨⟨5120000000,10240000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_434_469 : f1_434_469.accept 1 ⟨⟨5120000000,10240000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_434 done_p1_453 (by decide +kernel)
theorem done_p1_473 : p1_473.accept 1 ⟨⟨5120000000,10240000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_434_490 : f1_434_490.accept 1 ⟨⟨5120000000,10240000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_434_469 done_p1_473 (by decide +kernel)
theorem done_f1_355_490 : f1_355_490.accept 1 ⟨⟨5120000000,10240000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_355_429 done_f1_434_490 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
