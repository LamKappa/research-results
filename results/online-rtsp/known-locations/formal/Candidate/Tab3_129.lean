import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_16631 : p3_16631.accept 3 ⟨⟨92160000000,97280000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16646 : p3_16646.accept 3 ⟨⟨92160000000,97280000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16631_16657 : f3_16631_16657.accept 3 ⟨⟨92160000000,97280000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16631 done_p3_16646 (by decide +kernel)
theorem done_p3_16661 : p3_16661.accept 3 ⟨⟨97280000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16631_16672 : f3_16631_16672.accept 3 ⟨⟨92160000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16631_16657 done_p3_16661 (by decide +kernel)
theorem done_p3_16679 : p3_16679.accept 3 ⟨⟨92160000000,97280000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16693 : p3_16693.accept 3 ⟨⟨92160000000,97280000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16679_16704 : f3_16679_16704.accept 3 ⟨⟨92160000000,97280000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16679 done_p3_16693 (by decide +kernel)
theorem done_p3_16708 : p3_16708.accept 3 ⟨⟨97280000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16679_16719 : f3_16679_16719.accept 3 ⟨⟨92160000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16679_16704 done_p3_16708 (by decide +kernel)
theorem done_f3_16631_16719 : f3_16631_16719.accept 3 ⟨⟨92160000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16631_16672 done_f3_16679_16719 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
