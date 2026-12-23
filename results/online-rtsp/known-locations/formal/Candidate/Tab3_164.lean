import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20792 : p3_20792.accept 3 ⟨⟨143360000000,153600000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20809 : p3_20809.accept 3 ⟨⟨143360000000,153600000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20792_20818 : f3_20792_20818.accept 3 ⟨⟨143360000000,153600000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20792 done_p3_20809 (by decide +kernel)
theorem done_p3_20821 : p3_20821.accept 3 ⟨⟨153600000000,163840000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20792_20825 : f3_20792_20825.accept 3 ⟨⟨143360000000,163840000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20792_20818 done_p3_20821 (by decide +kernel)
theorem done_p3_20833 : p3_20833.accept 3 ⟨⟨143360000000,153600000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20854 : p3_20854.accept 3 ⟨⟨153600000000,163840000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20833_20858 : f3_20833_20858.accept 3 ⟨⟨143360000000,163840000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20833 done_p3_20854 (by decide +kernel)
theorem done_f3_20792_20858 : f3_20792_20858.accept 3 ⟨⟨143360000000,163840000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20792_20825 done_f3_20833_20858 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
