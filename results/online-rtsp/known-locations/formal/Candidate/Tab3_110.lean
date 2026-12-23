import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_14149 : p3_14149.accept 3 ⟨⟨61440000000,71680000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14174 : p3_14174.accept 3 ⟨⟨61440000000,66560000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14197 : p3_14197.accept 3 ⟨⟨66560000000,71680000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14174_14201 : f3_14174_14201.accept 3 ⟨⟨61440000000,71680000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14174 done_p3_14197 (by decide +kernel)
theorem done_f3_14149_14201 : f3_14149_14201.accept 3 ⟨⟨61440000000,71680000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14149 done_f3_14174_14201 (by decide +kernel)
theorem done_p3_14206 : p3_14206.accept 3 ⟨⟨71680000000,81920000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14223 : p3_14223.accept 3 ⟨⟨71680000000,81920000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14206_14234 : f3_14206_14234.accept 3 ⟨⟨71680000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14206 done_p3_14223 (by decide +kernel)
theorem done_f3_14149_14234 : f3_14149_14234.accept 3 ⟨⟨61440000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14149_14201 done_f3_14206_14234 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
