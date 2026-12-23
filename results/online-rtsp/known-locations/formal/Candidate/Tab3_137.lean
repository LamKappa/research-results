import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17608 : p3_17608.accept 3 ⟨⟨92160000000,97280000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17628 : p3_17628.accept 3 ⟨⟨97280000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17608_17649 : f3_17608_17649.accept 3 ⟨⟨92160000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17608 done_p3_17628 (by decide +kernel)
theorem done_p3_17654 : p3_17654.accept 3 ⟨⟨92160000000,102400000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17608_17676 : f3_17608_17676.accept 3 ⟨⟨92160000000,102400000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17608_17649 done_p3_17654 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
