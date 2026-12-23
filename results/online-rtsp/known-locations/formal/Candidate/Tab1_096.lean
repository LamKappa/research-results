import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_11604 : p1_11604.accept 1 ⟨⟨81920000000,92160000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11628 : p1_11628.accept 1 ⟨⟨92160000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11604_11650 : f1_11604_11650.accept 1 ⟨⟨81920000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11604 done_p1_11628 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
