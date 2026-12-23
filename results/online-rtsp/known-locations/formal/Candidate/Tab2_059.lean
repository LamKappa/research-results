import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_6669 : p2_6669.accept 2 ⟨⟨102400000000,107520000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6684 : p2_6684.accept 2 ⟨⟨107520000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6669_6699 : f2_6669_6699.accept 2 ⟨⟨102400000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6669 done_p2_6684 (by decide +kernel)
theorem done_p2_6704 : p2_6704.accept 2 ⟨⟨102400000000,107520000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6725 : p2_6725.accept 2 ⟨⟨107520000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6704_6746 : f2_6704_6746.accept 2 ⟨⟨102400000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6704 done_p2_6725 (by decide +kernel)
theorem done_f2_6669_6746 : f2_6669_6746.accept 2 ⟨⟨102400000000,112640000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6669_6699 done_f2_6704_6746 (by decide +kernel)
theorem done_p2_6751 : p2_6751.accept 2 ⟨⟨112640000000,122880000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6767 : p2_6767.accept 2 ⟨⟨112640000000,117760000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6791 : p2_6791.accept 2 ⟨⟨117760000000,122880000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6767_6797 : f2_6767_6797.accept 2 ⟨⟨112640000000,122880000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6767 done_p2_6791 (by decide +kernel)
theorem done_f2_6751_6797 : f2_6751_6797.accept 2 ⟨⟨112640000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6751 done_f2_6767_6797 (by decide +kernel)
theorem done_f2_6669_6797 : f2_6669_6797.accept 2 ⟨⟨102400000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6669_6746 done_f2_6751_6797 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
