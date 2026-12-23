import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4332 : p0_4332.accept 0 ⟨⟨20480000000,30720000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4347 : p0_4347.accept 0 ⟨⟨20480000000,30720000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4332_4358 : f0_4332_4358.accept 0 ⟨⟨20480000000,30720000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4332 done_p0_4347 (by decide +kernel)
theorem done_p0_4363 : p0_4363.accept 0 ⟨⟨30720000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4332_4385 : f0_4332_4385.accept 0 ⟨⟨20480000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4332_4358 done_p0_4363 (by decide +kernel)
theorem done_p0_4391 : p0_4391.accept 0 ⟨⟨20480000000,30720000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4406 : p0_4406.accept 0 ⟨⟨20480000000,30720000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4391_4417 : f0_4391_4417.accept 0 ⟨⟨20480000000,30720000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4391 done_p0_4406 (by decide +kernel)
theorem done_p0_4422 : p0_4422.accept 0 ⟨⟨30720000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4391_4428 : f0_4391_4428.accept 0 ⟨⟨20480000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4391_4417 done_p0_4422 (by decide +kernel)
theorem done_f0_4332_4428 : f0_4332_4428.accept 0 ⟨⟨20480000000,40960000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4332_4385 done_f0_4391_4428 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
