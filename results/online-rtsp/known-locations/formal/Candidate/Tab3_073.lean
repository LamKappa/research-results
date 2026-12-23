import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_9427 : p3_9427.accept 3 ⟨⟨40960000000,43520000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9442 : p3_9442.accept 3 ⟨⟨43520000000,46080000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9427_9455 : f3_9427_9455.accept 3 ⟨⟨40960000000,46080000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9427 done_p3_9442 (by decide +kernel)
theorem done_p3_9460 : p3_9460.accept 3 ⟨⟨40960000000,46080000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9427_9482 : f3_9427_9482.accept 3 ⟨⟨40960000000,46080000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9427_9455 done_p3_9460 (by decide +kernel)
theorem done_p3_9489 : p3_9489.accept 3 ⟨⟨46080000000,48640000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9502 : p3_9502.accept 3 ⟨⟨46080000000,48640000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9489_9513 : f3_9489_9513.accept 3 ⟨⟨46080000000,48640000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9489 done_p3_9502 (by decide +kernel)
theorem done_p3_9518 : p3_9518.accept 3 ⟨⟨48640000000,51200000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9533 : p3_9533.accept 3 ⟨⟨48640000000,51200000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9518_9544 : f3_9518_9544.accept 3 ⟨⟨48640000000,51200000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9518 done_p3_9533 (by decide +kernel)
theorem done_f3_9489_9544 : f3_9489_9544.accept 3 ⟨⟨46080000000,51200000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9489_9513 done_f3_9518_9544 (by decide +kernel)
theorem done_p3_9549 : p3_9549.accept 3 ⟨⟨46080000000,48640000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9575 : p3_9575.accept 3 ⟨⟨48640000000,51200000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9590 : p3_9590.accept 3 ⟨⟨48640000000,51200000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9575_9601 : f3_9575_9601.accept 3 ⟨⟨48640000000,51200000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9575 done_p3_9590 (by decide +kernel)
theorem done_f3_9549_9601 : f3_9549_9601.accept 3 ⟨⟨46080000000,51200000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9549 done_f3_9575_9601 (by decide +kernel)
theorem done_f3_9489_9601 : f3_9489_9601.accept 3 ⟨⟨46080000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9489_9544 done_f3_9549_9601 (by decide +kernel)
theorem done_f3_9427_9601 : f3_9427_9601.accept 3 ⟨⟨40960000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9427_9482 done_f3_9489_9601 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
