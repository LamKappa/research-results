import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_9484 : p4_9484.accept 4 ⟨⟨40960000000,46080000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9499 : p4_9499.accept 4 ⟨⟨40960000000,46080000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9484_9514 : f4_9484_9514.accept 4 ⟨⟨40960000000,46080000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9484 done_p4_9499 (by decide +kernel)
theorem done_p4_9519 : p4_9519.accept 4 ⟨⟨46080000000,51200000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9484_9541 : f4_9484_9541.accept 4 ⟨⟨40960000000,51200000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9484_9514 done_p4_9519 (by decide +kernel)
theorem done_p4_9547 : p4_9547.accept 4 ⟨⟨40960000000,46080000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9562 : p4_9562.accept 4 ⟨⟨40960000000,46080000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9547_9575 : f4_9547_9575.accept 4 ⟨⟨40960000000,46080000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9547 done_p4_9562 (by decide +kernel)
theorem done_p4_9580 : p4_9580.accept 4 ⟨⟨46080000000,51200000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9598 : p4_9598.accept 4 ⟨⟨46080000000,51200000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9580_9610 : f4_9580_9610.accept 4 ⟨⟨46080000000,51200000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9580 done_p4_9598 (by decide +kernel)
theorem done_f4_9547_9610 : f4_9547_9610.accept 4 ⟨⟨40960000000,51200000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9547_9575 done_f4_9580_9610 (by decide +kernel)
theorem done_f4_9484_9610 : f4_9484_9610.accept 4 ⟨⟨40960000000,51200000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_9484_9541 done_f4_9547_9610 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
