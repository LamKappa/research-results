import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3548 : p2_3548.accept 2 ⟨⟨40960000000,51200000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3557 : p2_3557.accept 2 ⟨⟨51200000000,61440000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3576 : p2_3576.accept 2 ⟨⟨51200000000,61440000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3557_3587 : f2_3557_3587.accept 2 ⟨⟨51200000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3557 done_p2_3576 (by decide +kernel)
theorem done_f2_3548_3587 : f2_3548_3587.accept 2 ⟨⟨40960000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3548 done_f2_3557_3587 (by decide +kernel)
theorem done_p2_3591 : p2_3591.accept 2 ⟨⟨40960000000,61440000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3548_3612 : f2_3548_3612.accept 2 ⟨⟨40960000000,61440000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3548_3587 done_p2_3591 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
