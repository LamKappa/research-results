import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_16726 : p3_16726.accept 3 ⟨⟨102400000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16748 : p3_16748.accept 3 ⟨⟨102400000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16726_16766 : f3_16726_16766.accept 3 ⟨⟨102400000000,112640000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16726 done_p3_16748 (by decide +kernel)
theorem done_p3_16771 : p3_16771.accept 3 ⟨⟨112640000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16726_16791 : f3_16726_16791.accept 3 ⟨⟨102400000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16726_16766 done_p3_16771 (by decide +kernel)
theorem done_p3_16799 : p3_16799.accept 3 ⟨⟨102400000000,107520000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16815 : p3_16815.accept 3 ⟨⟨107520000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16799_16822 : f3_16799_16822.accept 3 ⟨⟨102400000000,112640000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16799 done_p3_16815 (by decide +kernel)
theorem done_p3_16827 : p3_16827.accept 3 ⟨⟨102400000000,112640000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16799_16841 : f3_16799_16841.accept 3 ⟨⟨102400000000,112640000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16799_16822 done_p3_16827 (by decide +kernel)
theorem done_p3_16845 : p3_16845.accept 3 ⟨⟨112640000000,122880000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16859 : p3_16859.accept 3 ⟨⟨112640000000,122880000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16845_16870 : f3_16845_16870.accept 3 ⟨⟨112640000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16845 done_p3_16859 (by decide +kernel)
theorem done_f3_16799_16870 : f3_16799_16870.accept 3 ⟨⟨102400000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16799_16841 done_f3_16845_16870 (by decide +kernel)
theorem done_f3_16726_16870 : f3_16726_16870.accept 3 ⟨⟨102400000000,122880000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16726_16791 done_f3_16799_16870 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
