import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_19720 : p3_19720.accept 3 ⟨⟨102400000000,112640000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19747 : p3_19747.accept 3 ⟨⟨102400000000,112640000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19720_19769 : f3_19720_19769.accept 3 ⟨⟨102400000000,112640000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19720 done_p3_19747 (by decide +kernel)
theorem done_p3_19774 : p3_19774.accept 3 ⟨⟨112640000000,122880000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19795 : p3_19795.accept 3 ⟨⟨112640000000,122880000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19774_19806 : f3_19774_19806.accept 3 ⟨⟨112640000000,122880000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19774 done_p3_19795 (by decide +kernel)
theorem done_f3_19720_19806 : f3_19720_19806.accept 3 ⟨⟨102400000000,122880000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19720_19769 done_f3_19774_19806 (by decide +kernel)
theorem done_p3_19811 : p3_19811.accept 3 ⟨⟨102400000000,112640000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19839 : p3_19839.accept 3 ⟨⟨112640000000,122880000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19860 : p3_19860.accept 3 ⟨⟨112640000000,117760000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19874 : p3_19874.accept 3 ⟨⟨117760000000,122880000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19860_19887 : f3_19860_19887.accept 3 ⟨⟨112640000000,122880000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19860 done_p3_19874 (by decide +kernel)
theorem done_f3_19839_19887 : f3_19839_19887.accept 3 ⟨⟨112640000000,122880000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19839 done_f3_19860_19887 (by decide +kernel)
theorem done_f3_19811_19887 : f3_19811_19887.accept 3 ⟨⟨102400000000,122880000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19811 done_f3_19839_19887 (by decide +kernel)
theorem done_f3_19720_19887 : f3_19720_19887.accept 3 ⟨⟨102400000000,122880000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19720_19806 done_f3_19811_19887 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
