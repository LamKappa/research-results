import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4436 : p0_4436.accept 0 ⟨⟨20480000000,30720000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4455 : p0_4455.accept 0 ⟨⟨30720000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4436_4473 : f0_4436_4473.accept 0 ⟨⟨20480000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4436 done_p0_4455 (by decide +kernel)
theorem done_p0_4479 : p0_4479.accept 0 ⟨⟨20480000000,30720000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4504 : p0_4504.accept 0 ⟨⟨30720000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4479_4508 : f0_4479_4508.accept 0 ⟨⟨20480000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4479 done_p0_4504 (by decide +kernel)
theorem done_f0_4436_4508 : f0_4436_4508.accept 0 ⟨⟨20480000000,40960000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4436_4473 done_f0_4479_4508 (by decide +kernel)
theorem done_p0_4513 : p0_4513.accept 0 ⟨⟨20480000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4528 : p0_4528.accept 0 ⟨⟨20480000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4513_4539 : f0_4513_4539.accept 0 ⟨⟨20480000000,40960000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4513 done_p0_4528 (by decide +kernel)
theorem done_f0_4436_4539 : f0_4436_4539.accept 0 ⟨⟨20480000000,40960000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4436_4508 done_f0_4513_4539 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
