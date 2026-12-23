import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_6463 : p2_6463.accept 2 ⟨⟨92160000000,97280000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6479 : p2_6479.accept 2 ⟨⟨92160000000,94720000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6498 : p2_6498.accept 2 ⟨⟨94720000000,97280000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6479_6513 : f2_6479_6513.accept 2 ⟨⟨92160000000,97280000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6479 done_p2_6498 (by decide +kernel)
theorem done_f2_6463_6513 : f2_6463_6513.accept 2 ⟨⟨92160000000,97280000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6463 done_f2_6479_6513 (by decide +kernel)
theorem done_p2_6518 : p2_6518.accept 2 ⟨⟨97280000000,102400000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6536 : p2_6536.accept 2 ⟨⟨97280000000,102400000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6518_6550 : f2_6518_6550.accept 2 ⟨⟨97280000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6518 done_p2_6536 (by decide +kernel)
theorem done_f2_6463_6550 : f2_6463_6550.accept 2 ⟨⟨92160000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6463_6513 done_f2_6518_6550 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
