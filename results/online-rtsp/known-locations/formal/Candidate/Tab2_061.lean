import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_6941 : p2_6941.accept 2 ⟨⟨112640000000,122880000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6966 : p2_6966.accept 2 ⟨⟨112640000000,117760000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6981 : p2_6981.accept 2 ⟨⟨117760000000,122880000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6966_6992 : f2_6966_6992.accept 2 ⟨⟨112640000000,122880000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6966 done_p2_6981 (by decide +kernel)
theorem done_f2_6941_6992 : f2_6941_6992.accept 2 ⟨⟨112640000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6941 done_f2_6966_6992 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
