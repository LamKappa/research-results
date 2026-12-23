import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_22830 : p4_22830.accept 4 ⟨⟨143360000000,148480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22851 : p4_22851.accept 4 ⟨⟨148480000000,153600000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22830_22859 : f4_22830_22859.accept 4 ⟨⟨143360000000,153600000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_22830 done_p4_22851 (by decide +kernel)
theorem done_p4_22864 : p4_22864.accept 4 ⟨⟨143360000000,153600000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22830_22886 : f4_22830_22886.accept 4 ⟨⟨143360000000,153600000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22830_22859 done_p4_22864 (by decide +kernel)
theorem done_p4_22891 : p4_22891.accept 4 ⟨⟨153600000000,163840000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22907 : p4_22907.accept 4 ⟨⟨153600000000,163840000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22891_22921 : f4_22891_22921.accept 4 ⟨⟨153600000000,163840000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22891 done_p4_22907 (by decide +kernel)
theorem done_f4_22830_22921 : f4_22830_22921.accept 4 ⟨⟨143360000000,163840000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22830_22886 done_f4_22891_22921 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
