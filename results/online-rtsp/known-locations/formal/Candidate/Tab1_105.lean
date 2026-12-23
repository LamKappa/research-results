import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_12665 : p1_12665.accept 1 ⟨⟨92160000000,94720000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12679 : p1_12679.accept 1 ⟨⟨94720000000,97280000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12665_12694 : f1_12665_12694.accept 1 ⟨⟨92160000000,97280000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12665 done_p1_12679 (by decide +kernel)
theorem done_p1_12699 : p1_12699.accept 1 ⟨⟨92160000000,94720000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12713 : p1_12713.accept 1 ⟨⟨92160000000,94720000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12699_12730 : f1_12699_12730.accept 1 ⟨⟨92160000000,94720000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12699 done_p1_12713 (by decide +kernel)
theorem done_p1_12735 : p1_12735.accept 1 ⟨⟨94720000000,97280000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12761 : p1_12761.accept 1 ⟨⟨94720000000,96000000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12785 : p1_12785.accept 1 ⟨⟨96000000000,97280000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12761_12793 : f1_12761_12793.accept 1 ⟨⟨94720000000,97280000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12761 done_p1_12785 (by decide +kernel)
theorem done_f1_12735_12793 : f1_12735_12793.accept 1 ⟨⟨94720000000,97280000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12735 done_f1_12761_12793 (by decide +kernel)
theorem done_f1_12699_12793 : f1_12699_12793.accept 1 ⟨⟨92160000000,97280000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12699_12730 done_f1_12735_12793 (by decide +kernel)
theorem done_f1_12665_12793 : f1_12665_12793.accept 1 ⟨⟨92160000000,97280000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12665_12694 done_f1_12699_12793 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
