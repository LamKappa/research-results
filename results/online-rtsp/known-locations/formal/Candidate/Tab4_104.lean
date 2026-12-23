import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_13499 : p4_13499.accept 4 ⟨⟨102400000000,107520000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13514 : p4_13514.accept 4 ⟨⟨107520000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13499_13523 : f4_13499_13523.accept 4 ⟨⟨102400000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13499 done_p4_13514 (by decide +kernel)
theorem done_p4_13528 : p4_13528.accept 4 ⟨⟨102400000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13499_13546 : f4_13499_13546.accept 4 ⟨⟨102400000000,112640000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13499_13523 done_p4_13528 (by decide +kernel)
theorem done_p4_13551 : p4_13551.accept 4 ⟨⟨112640000000,117760000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13569 : p4_13569.accept 4 ⟨⟨117760000000,122880000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13551_13576 : f4_13551_13576.accept 4 ⟨⟨112640000000,122880000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13551 done_p4_13569 (by decide +kernel)
theorem done_p4_13581 : p4_13581.accept 4 ⟨⟨112640000000,122880000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13551_13603 : f4_13551_13603.accept 4 ⟨⟨112640000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13551_13576 done_p4_13581 (by decide +kernel)
theorem done_f4_13499_13603 : f4_13499_13603.accept 4 ⟨⟨102400000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_13499_13546 done_f4_13551_13603 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
