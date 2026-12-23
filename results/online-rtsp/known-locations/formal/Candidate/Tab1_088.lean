import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_10777 : p1_10777.accept 1 ⟨⟨81920000000,102400000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10792 : p1_10792.accept 1 ⟨⟨81920000000,102400000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10777_10811 : f1_10777_10811.accept 1 ⟨⟨81920000000,102400000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10777 done_p1_10792 (by decide +kernel)
theorem done_p1_10816 : p1_10816.accept 1 ⟨⟨102400000000,122880000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10829 : p1_10829.accept 1 ⟨⟨102400000000,122880000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10816_10848 : f1_10816_10848.accept 1 ⟨⟨102400000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10816 done_p1_10829 (by decide +kernel)
theorem done_f1_10777_10848 : f1_10777_10848.accept 1 ⟨⟨81920000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10777_10811 done_f1_10816_10848 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
