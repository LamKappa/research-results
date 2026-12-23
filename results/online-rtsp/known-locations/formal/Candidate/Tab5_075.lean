import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_9454 : p5_9454.accept 5 ⟨⟨20480000000,25600000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9469 : p5_9469.accept 5 ⟨⟨20480000000,25600000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9454_9480 : f5_9454_9480.accept 5 ⟨⟨20480000000,25600000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9454 done_p5_9469 (by decide +kernel)
theorem done_p5_9485 : p5_9485.accept 5 ⟨⟨25600000000,30720000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9500 : p5_9500.accept 5 ⟨⟨25600000000,30720000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9485_9511 : f5_9485_9511.accept 5 ⟨⟨25600000000,30720000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9485 done_p5_9500 (by decide +kernel)
theorem done_f5_9454_9511 : f5_9454_9511.accept 5 ⟨⟨20480000000,30720000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9454_9480 done_f5_9485_9511 (by decide +kernel)
theorem done_p5_9517 : p5_9517.accept 5 ⟨⟨20480000000,25600000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9532 : p5_9532.accept 5 ⟨⟨20480000000,25600000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9517_9543 : f5_9517_9543.accept 5 ⟨⟨20480000000,25600000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9517 done_p5_9532 (by decide +kernel)
theorem done_p5_9548 : p5_9548.accept 5 ⟨⟨25600000000,30720000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9563 : p5_9563.accept 5 ⟨⟨25600000000,30720000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9548_9574 : f5_9548_9574.accept 5 ⟨⟨25600000000,30720000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9548 done_p5_9563 (by decide +kernel)
theorem done_f5_9517_9574 : f5_9517_9574.accept 5 ⟨⟨20480000000,30720000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9517_9543 done_f5_9548_9574 (by decide +kernel)
theorem done_f5_9454_9574 : f5_9454_9574.accept 5 ⟨⟨20480000000,30720000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_9454_9511 done_f5_9517_9574 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
