import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_13125 : p1_13125.accept 1 ⟨⟨102400000000,107520000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13145 : p1_13145.accept 1 ⟨⟨107520000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13125_13166 : f1_13125_13166.accept 1 ⟨⟨102400000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13125 done_p1_13145 (by decide +kernel)
theorem done_p1_13171 : p1_13171.accept 1 ⟨⟨102400000000,107520000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13192 : p1_13192.accept 1 ⟨⟨107520000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13171_13197 : f1_13171_13197.accept 1 ⟨⟨102400000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13171 done_p1_13192 (by decide +kernel)
theorem done_f1_13125_13197 : f1_13125_13197.accept 1 ⟨⟨102400000000,112640000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13125_13166 done_f1_13171_13197 (by decide +kernel)
theorem done_p1_13202 : p1_13202.accept 1 ⟨⟨112640000000,122880000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13217 : p1_13217.accept 1 ⟨⟨112640000000,122880000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13202_13228 : f1_13202_13228.accept 1 ⟨⟨112640000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13202 done_p1_13217 (by decide +kernel)
theorem done_f1_13125_13228 : f1_13125_13228.accept 1 ⟨⟨102400000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13125_13197 done_f1_13202_13228 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
