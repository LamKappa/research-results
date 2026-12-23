import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_22396 : p5_22396.accept 5 ⟨⟨92160000000,97280000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22411 : p5_22411.accept 5 ⟨⟨92160000000,97280000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22396_22422 : f5_22396_22422.accept 5 ⟨⟨92160000000,97280000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22396 done_p5_22411 (by decide +kernel)
theorem done_p5_22427 : p5_22427.accept 5 ⟨⟨97280000000,102400000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22442 : p5_22442.accept 5 ⟨⟨97280000000,102400000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22427_22453 : f5_22427_22453.accept 5 ⟨⟨97280000000,102400000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22427 done_p5_22442 (by decide +kernel)
theorem done_f5_22396_22453 : f5_22396_22453.accept 5 ⟨⟨92160000000,102400000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22396_22422 done_f5_22427_22453 (by decide +kernel)
theorem done_p5_22459 : p5_22459.accept 5 ⟨⟨92160000000,97280000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22474 : p5_22474.accept 5 ⟨⟨92160000000,97280000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22459_22485 : f5_22459_22485.accept 5 ⟨⟨92160000000,97280000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22459 done_p5_22474 (by decide +kernel)
theorem done_p5_22490 : p5_22490.accept 5 ⟨⟨97280000000,102400000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22505 : p5_22505.accept 5 ⟨⟨97280000000,102400000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22490_22516 : f5_22490_22516.accept 5 ⟨⟨97280000000,102400000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22490 done_p5_22505 (by decide +kernel)
theorem done_f5_22459_22516 : f5_22459_22516.accept 5 ⟨⟨92160000000,102400000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22459_22485 done_f5_22490_22516 (by decide +kernel)
theorem done_f5_22396_22516 : f5_22396_22516.accept 5 ⟨⟨92160000000,102400000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_22396_22453 done_f5_22459_22516 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
