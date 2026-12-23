import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_10380 : p5_10380.accept 5 ⟨⟨20480000000,30720000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10396 : p5_10396.accept 5 ⟨⟨20480000000,30720000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10380_10407 : f5_10380_10407.accept 5 ⟨⟨20480000000,30720000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10380 done_p5_10396 (by decide +kernel)
theorem done_p5_10412 : p5_10412.accept 5 ⟨⟨30720000000,40960000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10427 : p5_10427.accept 5 ⟨⟨30720000000,40960000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10412_10438 : f5_10412_10438.accept 5 ⟨⟨30720000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10412 done_p5_10427 (by decide +kernel)
theorem done_f5_10380_10438 : f5_10380_10438.accept 5 ⟨⟨20480000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10380_10407 done_f5_10412_10438 (by decide +kernel)
theorem done_p5_10444 : p5_10444.accept 5 ⟨⟨20480000000,30720000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10459 : p5_10459.accept 5 ⟨⟨20480000000,30720000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10444_10470 : f5_10444_10470.accept 5 ⟨⟨20480000000,30720000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10444 done_p5_10459 (by decide +kernel)
theorem done_p5_10475 : p5_10475.accept 5 ⟨⟨30720000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10444_10493 : f5_10444_10493.accept 5 ⟨⟨20480000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10444_10470 done_p5_10475 (by decide +kernel)
theorem done_f5_10380_10493 : f5_10380_10493.accept 5 ⟨⟨20480000000,40960000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_10380_10438 done_f5_10444_10493 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
