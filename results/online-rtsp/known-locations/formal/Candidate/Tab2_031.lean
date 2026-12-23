import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3619 : p2_3619.accept 2 ⟨⟨61440000000,71680000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3640 : p2_3640.accept 2 ⟨⟨61440000000,71680000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3619_3647 : f2_3619_3647.accept 2 ⟨⟨61440000000,71680000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3619 done_p2_3640 (by decide +kernel)
theorem done_p2_3652 : p2_3652.accept 2 ⟨⟨71680000000,81920000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3667 : p2_3667.accept 2 ⟨⟨71680000000,81920000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3652_3678 : f2_3652_3678.accept 2 ⟨⟨71680000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3652 done_p2_3667 (by decide +kernel)
theorem done_f2_3619_3678 : f2_3619_3678.accept 2 ⟨⟨61440000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3619_3647 done_f2_3652_3678 (by decide +kernel)
theorem done_p2_3684 : p2_3684.accept 2 ⟨⟨61440000000,71680000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3709 : p2_3709.accept 2 ⟨⟨61440000000,71680000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3684_3726 : f2_3684_3726.accept 2 ⟨⟨61440000000,71680000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3684 done_p2_3709 (by decide +kernel)
theorem done_p2_3730 : p2_3730.accept 2 ⟨⟨71680000000,81920000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3684_3747 : f2_3684_3747.accept 2 ⟨⟨61440000000,81920000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3684_3726 done_p2_3730 (by decide +kernel)
theorem done_f2_3619_3747 : f2_3619_3747.accept 2 ⟨⟨61440000000,81920000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3619_3678 done_f2_3684_3747 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
