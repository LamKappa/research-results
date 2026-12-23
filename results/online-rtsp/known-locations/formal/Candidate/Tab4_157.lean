import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_20592 : p4_20592.accept 4 ⟨⟨102400000000,104960000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20617 : p4_20617.accept 4 ⟨⟨104960000000,107520000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20592_20637 : f4_20592_20637.accept 4 ⟨⟨102400000000,107520000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20592 done_p4_20617 (by decide +kernel)
theorem done_p4_20642 : p4_20642.accept 4 ⟨⟨102400000000,104960000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20654 : p4_20654.accept 4 ⟨⟨104960000000,107520000000⟩,⟨230400000000,232960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20669 : p4_20669.accept 4 ⟨⟨104960000000,107520000000⟩,⟨232960000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20654_20678 : f4_20654_20678.accept 4 ⟨⟨104960000000,107520000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20654 done_p4_20669 (by decide +kernel)
theorem done_f4_20642_20678 : f4_20642_20678.accept 4 ⟨⟨102400000000,107520000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20642 done_f4_20654_20678 (by decide +kernel)
theorem done_f4_20592_20678 : f4_20592_20678.accept 4 ⟨⟨102400000000,107520000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20592_20637 done_f4_20642_20678 (by decide +kernel)
theorem done_p4_20683 : p4_20683.accept 4 ⟨⟨107520000000,112640000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20701 : p4_20701.accept 4 ⟨⟨107520000000,112640000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20683_20723 : f4_20683_20723.accept 4 ⟨⟨107520000000,112640000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20683 done_p4_20701 (by decide +kernel)
theorem done_f4_20592_20723 : f4_20592_20723.accept 4 ⟨⟨102400000000,112640000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20592_20678 done_f4_20683_20723 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
