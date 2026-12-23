import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_13714 : p5_13714.accept 5 ⟨⟨40960000000,46080000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13739 : p5_13739.accept 5 ⟨⟨40960000000,46080000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13714_13752 : f5_13714_13752.accept 5 ⟨⟨40960000000,46080000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13714 done_p5_13739 (by decide +kernel)
theorem done_p5_13758 : p5_13758.accept 5 ⟨⟨46080000000,51200000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13780 : p5_13780.accept 5 ⟨⟨46080000000,51200000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13758_13801 : f5_13758_13801.accept 5 ⟨⟨46080000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13758 done_p5_13780 (by decide +kernel)
theorem done_f5_13714_13801 : f5_13714_13801.accept 5 ⟨⟨40960000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13714_13752 done_f5_13758_13801 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
