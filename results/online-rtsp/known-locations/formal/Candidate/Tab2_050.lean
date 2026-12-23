import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5518 : p2_5518.accept 2 ⟨⟨102400000000,104960000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5536 : p2_5536.accept 2 ⟨⟨104960000000,107520000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5558 : p2_5558.accept 2 ⟨⟨104960000000,107520000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5536_5571 : f2_5536_5571.accept 2 ⟨⟨104960000000,107520000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5536 done_p2_5558 (by decide +kernel)
theorem done_f2_5518_5571 : f2_5518_5571.accept 2 ⟨⟨102400000000,107520000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5518 done_f2_5536_5571 (by decide +kernel)
theorem done_p2_5573 : p2_5573.accept 2 ⟨⟨102400000000,107520000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5518_5574 : f2_5518_5574.accept 2 ⟨⟨102400000000,107520000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5518_5571 done_p2_5573 (by decide +kernel)
theorem done_p2_5578 : p2_5578.accept 2 ⟨⟨107520000000,112640000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5518_5587 : f2_5518_5587.accept 2 ⟨⟨102400000000,112640000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5518_5574 done_p2_5578 (by decide +kernel)
theorem done_p2_5591 : p2_5591.accept 2 ⟨⟨102400000000,112640000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5518_5608 : f2_5518_5608.accept 2 ⟨⟨102400000000,112640000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5518_5587 done_p2_5591 (by decide +kernel)
theorem done_p2_5614 : p2_5614.accept 2 ⟨⟨112640000000,122880000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5635 : p2_5635.accept 2 ⟨⟨112640000000,117760000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5651 : p2_5651.accept 2 ⟨⟨117760000000,122880000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5635_5659 : f2_5635_5659.accept 2 ⟨⟨112640000000,122880000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5635 done_p2_5651 (by decide +kernel)
theorem done_f2_5614_5659 : f2_5614_5659.accept 2 ⟨⟨112640000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5614 done_f2_5635_5659 (by decide +kernel)
theorem done_f2_5518_5659 : f2_5518_5659.accept 2 ⟨⟨102400000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5518_5608 done_f2_5614_5659 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
