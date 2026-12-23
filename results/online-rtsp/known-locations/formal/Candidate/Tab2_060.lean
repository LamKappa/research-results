import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_6805 : p2_6805.accept 2 ⟨⟨102400000000,107520000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6827 : p2_6827.accept 2 ⟨⟨107520000000,112640000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6855 : p2_6855.accept 2 ⟨⟨107520000000,112640000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6827_6874 : f2_6827_6874.accept 2 ⟨⟨107520000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6827 done_p2_6855 (by decide +kernel)
theorem done_f2_6805_6874 : f2_6805_6874.accept 2 ⟨⟨102400000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6805 done_f2_6827_6874 (by decide +kernel)
theorem done_p2_6880 : p2_6880.accept 2 ⟨⟨102400000000,107520000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6907 : p2_6907.accept 2 ⟨⟨102400000000,107520000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6880_6920 : f2_6880_6920.accept 2 ⟨⟨102400000000,107520000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6880 done_p2_6907 (by decide +kernel)
theorem done_p2_6924 : p2_6924.accept 2 ⟨⟨107520000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6880_6935 : f2_6880_6935.accept 2 ⟨⟨102400000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6880_6920 done_p2_6924 (by decide +kernel)
theorem done_f2_6805_6935 : f2_6805_6935.accept 2 ⟨⟨102400000000,112640000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6805_6874 done_f2_6880_6935 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
