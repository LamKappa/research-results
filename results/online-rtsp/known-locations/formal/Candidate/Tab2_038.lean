import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4389 : p2_4389.accept 2 ⟨⟨112640000000,117760000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4417 : p2_4417.accept 2 ⟨⟨112640000000,115200000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4433 : p2_4433.accept 2 ⟨⟨112640000000,113920000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4462 : p2_4462.accept 2 ⟨⟨113920000000,115200000000⟩,⟨28160000000,29440000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4487 : p2_4487.accept 2 ⟨⟨113920000000,115200000000⟩,⟨29440000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4462_4490 : f2_4462_4490.accept 2 ⟨⟨113920000000,115200000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4462 done_p2_4487 (by decide +kernel)
theorem done_f2_4433_4490 : f2_4433_4490.accept 2 ⟨⟨112640000000,115200000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4433 done_f2_4462_4490 (by decide +kernel)
theorem done_f2_4417_4490 : f2_4417_4490.accept 2 ⟨⟨112640000000,115200000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4417 done_f2_4433_4490 (by decide +kernel)
theorem done_p2_4495 : p2_4495.accept 2 ⟨⟨115200000000,116480000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4517 : p2_4517.accept 2 ⟨⟨116480000000,117760000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4495_4522 : f2_4495_4522.accept 2 ⟨⟨115200000000,117760000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4495 done_p2_4517 (by decide +kernel)
theorem done_p2_4524 : p2_4524.accept 2 ⟨⟨115200000000,117760000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4495_4525 : f2_4495_4525.accept 2 ⟨⟨115200000000,117760000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4495_4522 done_p2_4524 (by decide +kernel)
theorem done_f2_4417_4525 : f2_4417_4525.accept 2 ⟨⟨112640000000,117760000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4417_4490 done_f2_4495_4525 (by decide +kernel)
theorem done_f2_4389_4525 : f2_4389_4525.accept 2 ⟨⟨112640000000,117760000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4389 done_f2_4417_4525 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
