import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_19236 : p3_19236.accept 3 ⟨⟨102400000000,112640000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19259 : p3_19259.accept 3 ⟨⟨102400000000,112640000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19236_19274 : f3_19236_19274.accept 3 ⟨⟨102400000000,112640000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19236 done_p3_19259 (by decide +kernel)
theorem done_p3_19279 : p3_19279.accept 3 ⟨⟨112640000000,117760000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19295 : p3_19295.accept 3 ⟨⟨117760000000,122880000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19279_19314 : f3_19279_19314.accept 3 ⟨⟨112640000000,122880000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19279 done_p3_19295 (by decide +kernel)
theorem done_p3_19318 : p3_19318.accept 3 ⟨⟨112640000000,117760000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19333 : p3_19333.accept 3 ⟨⟨117760000000,122880000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19318_19351 : f3_19318_19351.accept 3 ⟨⟨112640000000,122880000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19318 done_p3_19333 (by decide +kernel)
theorem done_f3_19279_19351 : f3_19279_19351.accept 3 ⟨⟨112640000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19279_19314 done_f3_19318_19351 (by decide +kernel)
theorem done_f3_19236_19351 : f3_19236_19351.accept 3 ⟨⟨102400000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19236_19274 done_f3_19279_19351 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
