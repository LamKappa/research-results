import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_19357 : p3_19357.accept 3 ⟨⟨102400000000,112640000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19384 : p3_19384.accept 3 ⟨⟨102400000000,107520000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19407 : p3_19407.accept 3 ⟨⟨107520000000,112640000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19384_19413 : f3_19384_19413.accept 3 ⟨⟨102400000000,112640000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19384 done_p3_19407 (by decide +kernel)
theorem done_f3_19357_19413 : f3_19357_19413.accept 3 ⟨⟨102400000000,112640000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19357 done_f3_19384_19413 (by decide +kernel)
theorem done_p3_19418 : p3_19418.accept 3 ⟨⟨112640000000,117760000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19425 : p3_19425.accept 3 ⟨⟨117760000000,122880000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19418_19445 : f3_19418_19445.accept 3 ⟨⟨112640000000,122880000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19418 done_p3_19425 (by decide +kernel)
theorem done_p3_19449 : p3_19449.accept 3 ⟨⟨112640000000,122880000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19418_19466 : f3_19418_19466.accept 3 ⟨⟨112640000000,122880000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19418_19445 done_p3_19449 (by decide +kernel)
theorem done_f3_19357_19466 : f3_19357_19466.accept 3 ⟨⟨102400000000,122880000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19357_19413 done_f3_19418_19466 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
