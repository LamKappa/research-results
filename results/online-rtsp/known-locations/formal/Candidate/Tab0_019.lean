import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_2356 : p0_2356.accept 0 ⟨⟨25600000000,28160000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2369 : p0_2369.accept 0 ⟨⟨25600000000,28160000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2356_2386 : f0_2356_2386.accept 0 ⟨⟨25600000000,28160000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2356 done_p0_2369 (by decide +kernel)
theorem done_p0_2390 : p0_2390.accept 0 ⟨⟨28160000000,30720000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2400 : p0_2400.accept 0 ⟨⟨28160000000,30720000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2390_2419 : f0_2390_2419.accept 0 ⟨⟨28160000000,30720000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2390 done_p0_2400 (by decide +kernel)
theorem done_f0_2356_2419 : f0_2356_2419.accept 0 ⟨⟨25600000000,30720000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2356_2386 done_f0_2390_2419 (by decide +kernel)
theorem done_p0_2424 : p0_2424.accept 0 ⟨⟨25600000000,28160000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2448 : p0_2448.accept 0 ⟨⟨28160000000,30720000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2467 : p0_2467.accept 0 ⟨⟨28160000000,30720000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2448_2478 : f0_2448_2478.accept 0 ⟨⟨28160000000,30720000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2448 done_p0_2467 (by decide +kernel)
theorem done_f0_2424_2478 : f0_2424_2478.accept 0 ⟨⟨25600000000,30720000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_2424 done_f0_2448_2478 (by decide +kernel)
theorem done_f0_2356_2478 : f0_2356_2478.accept 0 ⟨⟨25600000000,30720000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_2356_2419 done_f0_2424_2478 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
