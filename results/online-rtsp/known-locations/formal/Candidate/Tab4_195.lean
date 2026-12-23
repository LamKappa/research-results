import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_25411 : p4_25411.accept 4 ⟨⟨143360000000,148480000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25437 : p4_25437.accept 4 ⟨⟨148480000000,153600000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25411_25448 : f4_25411_25448.accept 4 ⟨⟨143360000000,153600000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_25411 done_p4_25437 (by decide +kernel)
theorem done_p4_25454 : p4_25454.accept 4 ⟨⟨143360000000,148480000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25469 : p4_25469.accept 4 ⟨⟨143360000000,148480000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25454_25482 : f4_25454_25482.accept 4 ⟨⟨143360000000,148480000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25454 done_p4_25469 (by decide +kernel)
theorem done_p4_25485 : p4_25485.accept 4 ⟨⟨148480000000,153600000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25454_25489 : f4_25454_25489.accept 4 ⟨⟨143360000000,153600000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25454_25482 done_p4_25485 (by decide +kernel)
theorem done_f4_25411_25489 : f4_25411_25489.accept 4 ⟨⟨143360000000,153600000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_25411_25448 done_f4_25454_25489 (by decide +kernel)
theorem done_p4_25495 : p4_25495.accept 4 ⟨⟨153600000000,163840000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25511 : p4_25511.accept 4 ⟨⟨153600000000,163840000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25495_25522 : f4_25495_25522.accept 4 ⟨⟨153600000000,163840000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25495 done_p4_25511 (by decide +kernel)
theorem done_f4_25411_25522 : f4_25411_25522.accept 4 ⟨⟨143360000000,163840000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25411_25489 done_f4_25495_25522 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
