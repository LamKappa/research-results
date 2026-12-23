import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_13609 : p4_13609.accept 4 ⟨⟨102400000000,107520000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13619 : p4_13619.accept 4 ⟨⟨107520000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13609_13634 : f4_13609_13634.accept 4 ⟨⟨102400000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13609 done_p4_13619 (by decide +kernel)
theorem done_p4_13639 : p4_13639.accept 4 ⟨⟨102400000000,107520000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13656 : p4_13656.accept 4 ⟨⟨107520000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13639_13667 : f4_13639_13667.accept 4 ⟨⟨102400000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13639 done_p4_13656 (by decide +kernel)
theorem done_f4_13609_13667 : f4_13609_13667.accept 4 ⟨⟨102400000000,112640000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13609_13634 done_f4_13639_13667 (by decide +kernel)
theorem done_p4_13673 : p4_13673.accept 4 ⟨⟨112640000000,122880000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13700 : p4_13700.accept 4 ⟨⟨112640000000,117760000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13717 : p4_13717.accept 4 ⟨⟨117760000000,122880000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13700_13728 : f4_13700_13728.accept 4 ⟨⟨112640000000,122880000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13700 done_p4_13717 (by decide +kernel)
theorem done_f4_13673_13728 : f4_13673_13728.accept 4 ⟨⟨112640000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_13673 done_f4_13700_13728 (by decide +kernel)
theorem done_f4_13609_13728 : f4_13609_13728.accept 4 ⟨⟨102400000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_13609_13667 done_f4_13673_13728 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
