import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5665 : p2_5665.accept 2 ⟨⟨102400000000,112640000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5689 : p2_5689.accept 2 ⟨⟨102400000000,107520000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5704 : p2_5704.accept 2 ⟨⟨107520000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5689_5715 : f2_5689_5715.accept 2 ⟨⟨102400000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5689 done_p2_5704 (by decide +kernel)
theorem done_f2_5665_5715 : f2_5665_5715.accept 2 ⟨⟨102400000000,112640000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5665 done_f2_5689_5715 (by decide +kernel)
theorem done_p2_5721 : p2_5721.accept 2 ⟨⟨112640000000,122880000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5746 : p2_5746.accept 2 ⟨⟨112640000000,122880000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5721_5760 : f2_5721_5760.accept 2 ⟨⟨112640000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5721 done_p2_5746 (by decide +kernel)
theorem done_f2_5665_5760 : f2_5665_5760.accept 2 ⟨⟨102400000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5665_5715 done_f2_5721_5760 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
