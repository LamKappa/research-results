import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14778 : p4_14778.accept 4 ⟨⟨92160000000,94720000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14800 : p4_14800.accept 4 ⟨⟨94720000000,97280000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14813 : p4_14813.accept 4 ⟨⟨94720000000,97280000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14800_14824 : f4_14800_14824.accept 4 ⟨⟨94720000000,97280000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14800 done_p4_14813 (by decide +kernel)
theorem done_f4_14778_14824 : f4_14778_14824.accept 4 ⟨⟨92160000000,97280000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14778 done_f4_14800_14824 (by decide +kernel)
theorem done_p4_14829 : p4_14829.accept 4 ⟨⟨92160000000,94720000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14842 : p4_14842.accept 4 ⟨⟨92160000000,94720000000⟩,⟨161280000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14829_14854 : f4_14829_14854.accept 4 ⟨⟨92160000000,94720000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14829 done_p4_14842 (by decide +kernel)
theorem done_p4_14859 : p4_14859.accept 4 ⟨⟨94720000000,97280000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14874 : p4_14874.accept 4 ⟨⟨94720000000,97280000000⟩,⟨161280000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14859_14887 : f4_14859_14887.accept 4 ⟨⟨94720000000,97280000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14859 done_p4_14874 (by decide +kernel)
theorem done_f4_14829_14887 : f4_14829_14887.accept 4 ⟨⟨92160000000,97280000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14829_14854 done_f4_14859_14887 (by decide +kernel)
theorem done_f4_14778_14887 : f4_14778_14887.accept 4 ⟨⟨92160000000,97280000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14778_14824 done_f4_14829_14887 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
