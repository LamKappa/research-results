import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8668 : p2_8668.accept 2 ⟨⟨102400000000,107520000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8695 : p2_8695.accept 2 ⟨⟨107520000000,112640000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8710 : p2_8710.accept 2 ⟨⟨107520000000,112640000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8695_8719 : f2_8695_8719.accept 2 ⟨⟨107520000000,112640000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8695 done_p2_8710 (by decide +kernel)
theorem done_f2_8668_8719 : f2_8668_8719.accept 2 ⟨⟨102400000000,112640000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8668 done_f2_8695_8719 (by decide +kernel)
theorem done_p2_8724 : p2_8724.accept 2 ⟨⟨102400000000,107520000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8740 : p2_8740.accept 2 ⟨⟨107520000000,112640000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8724_8760 : f2_8724_8760.accept 2 ⟨⟨102400000000,112640000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8724 done_p2_8740 (by decide +kernel)
theorem done_f2_8668_8760 : f2_8668_8760.accept 2 ⟨⟨102400000000,112640000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8668_8719 done_f2_8724_8760 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
