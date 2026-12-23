import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_16789 : p5_16789.accept 5 ⟨⟨40960000000,46080000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16804 : p5_16804.accept 5 ⟨⟨40960000000,46080000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16789_16815 : f5_16789_16815.accept 5 ⟨⟨40960000000,46080000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16789 done_p5_16804 (by decide +kernel)
theorem done_p5_16820 : p5_16820.accept 5 ⟨⟨46080000000,51200000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16835 : p5_16835.accept 5 ⟨⟨46080000000,51200000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16820_16846 : f5_16820_16846.accept 5 ⟨⟨46080000000,51200000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16820 done_p5_16835 (by decide +kernel)
theorem done_f5_16789_16846 : f5_16789_16846.accept 5 ⟨⟨40960000000,51200000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16789_16815 done_f5_16820_16846 (by decide +kernel)
theorem done_p5_16852 : p5_16852.accept 5 ⟨⟨40960000000,46080000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16867 : p5_16867.accept 5 ⟨⟨40960000000,46080000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16852_16878 : f5_16852_16878.accept 5 ⟨⟨40960000000,46080000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16852 done_p5_16867 (by decide +kernel)
theorem done_p5_16883 : p5_16883.accept 5 ⟨⟨46080000000,51200000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16898 : p5_16898.accept 5 ⟨⟨46080000000,51200000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16883_16909 : f5_16883_16909.accept 5 ⟨⟨46080000000,51200000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16883 done_p5_16898 (by decide +kernel)
theorem done_f5_16852_16909 : f5_16852_16909.accept 5 ⟨⟨40960000000,51200000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16852_16878 done_f5_16883_16909 (by decide +kernel)
theorem done_f5_16789_16909 : f5_16789_16909.accept 5 ⟨⟨40960000000,51200000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_16789_16846 done_f5_16852_16909 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
