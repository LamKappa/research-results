import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14993 : p4_14993.accept 4 ⟨⟨102400000000,112640000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15019 : p4_15019.accept 4 ⟨⟨102400000000,107520000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15037 : p4_15037.accept 4 ⟨⟨107520000000,112640000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15019_15043 : f4_15019_15043.accept 4 ⟨⟨102400000000,112640000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15019 done_p4_15037 (by decide +kernel)
theorem done_f4_14993_15043 : f4_14993_15043.accept 4 ⟨⟨102400000000,112640000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14993 done_f4_15019_15043 (by decide +kernel)
theorem done_p4_15049 : p4_15049.accept 4 ⟨⟨112640000000,122880000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15068 : p4_15068.accept 4 ⟨⟨112640000000,122880000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15049_15082 : f4_15049_15082.accept 4 ⟨⟨112640000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15049 done_p4_15068 (by decide +kernel)
theorem done_f4_14993_15082 : f4_14993_15082.accept 4 ⟨⟨102400000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14993_15043 done_f4_15049_15082 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
