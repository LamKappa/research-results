import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_10049 : p4_10049.accept 4 ⟨⟨61440000000,66560000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10075 : p4_10075.accept 4 ⟨⟨66560000000,71680000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10049_10090 : f4_10049_10090.accept 4 ⟨⟨61440000000,71680000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10049 done_p4_10075 (by decide +kernel)
theorem done_p4_10096 : p4_10096.accept 4 ⟨⟨61440000000,66560000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10123 : p4_10123.accept 4 ⟨⟨66560000000,71680000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10096_10143 : f4_10096_10143.accept 4 ⟨⟨61440000000,71680000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10096 done_p4_10123 (by decide +kernel)
theorem done_f4_10049_10143 : f4_10049_10143.accept 4 ⟨⟨61440000000,71680000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_10049_10090 done_f4_10096_10143 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
