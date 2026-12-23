import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_22780 : p5_22780.accept 5 ⟨⟨102400000000,107520000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22797 : p5_22797.accept 5 ⟨⟨102400000000,107520000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22780_22814 : f5_22780_22814.accept 5 ⟨⟨102400000000,107520000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22780 done_p5_22797 (by decide +kernel)
theorem done_p5_22820 : p5_22820.accept 5 ⟨⟨107520000000,112640000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22843 : p5_22843.accept 5 ⟨⟨107520000000,112640000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22820_22861 : f5_22820_22861.accept 5 ⟨⟨107520000000,112640000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22820 done_p5_22843 (by decide +kernel)
theorem done_f5_22780_22861 : f5_22780_22861.accept 5 ⟨⟨102400000000,112640000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22780_22814 done_f5_22820_22861 (by decide +kernel)
theorem done_p5_22867 : p5_22867.accept 5 ⟨⟨102400000000,107520000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22892 : p5_22892.accept 5 ⟨⟨102400000000,107520000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22867_22915 : f5_22867_22915.accept 5 ⟨⟨102400000000,107520000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22867 done_p5_22892 (by decide +kernel)
theorem done_p5_22921 : p5_22921.accept 5 ⟨⟨107520000000,112640000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22944 : p5_22944.accept 5 ⟨⟨107520000000,112640000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22921_22962 : f5_22921_22962.accept 5 ⟨⟨107520000000,112640000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22921 done_p5_22944 (by decide +kernel)
theorem done_f5_22867_22962 : f5_22867_22962.accept 5 ⟨⟨102400000000,112640000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22867_22915 done_f5_22921_22962 (by decide +kernel)
theorem done_f5_22780_22962 : f5_22780_22962.accept 5 ⟨⟨102400000000,112640000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_22780_22861 done_f5_22867_22962 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
