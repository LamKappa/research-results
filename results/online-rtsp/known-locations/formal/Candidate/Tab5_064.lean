import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7980 : p5_7980.accept 5 ⟨⟨30720000000,33280000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8001 : p5_8001.accept 5 ⟨⟨33280000000,35840000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7980_8013 : f5_7980_8013.accept 5 ⟨⟨30720000000,35840000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_7980 done_p5_8001 (by decide +kernel)
theorem done_p5_8018 : p5_8018.accept 5 ⟨⟨30720000000,35840000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7980_8036 : f5_7980_8036.accept 5 ⟨⟨30720000000,35840000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7980_8013 done_p5_8018 (by decide +kernel)
theorem done_p5_8042 : p5_8042.accept 5 ⟨⟨35840000000,38400000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8058 : p5_8058.accept 5 ⟨⟨38400000000,40960000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8042_8074 : f5_8042_8074.accept 5 ⟨⟨35840000000,40960000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_8042 done_p5_8058 (by decide +kernel)
theorem done_p5_8079 : p5_8079.accept 5 ⟨⟨35840000000,40960000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8042_8099 : f5_8042_8099.accept 5 ⟨⟨35840000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_8042_8074 done_p5_8079 (by decide +kernel)
theorem done_f5_7980_8099 : f5_7980_8099.accept 5 ⟨⟨30720000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7980_8036 done_f5_8042_8099 (by decide +kernel)
theorem done_p5_8105 : p5_8105.accept 5 ⟨⟨30720000000,35840000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8120 : p5_8120.accept 5 ⟨⟨30720000000,35840000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8105_8131 : f5_8105_8131.accept 5 ⟨⟨30720000000,35840000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8105 done_p5_8120 (by decide +kernel)
theorem done_p5_8136 : p5_8136.accept 5 ⟨⟨35840000000,40960000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8151 : p5_8151.accept 5 ⟨⟨35840000000,40960000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8136_8162 : f5_8136_8162.accept 5 ⟨⟨35840000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8136 done_p5_8151 (by decide +kernel)
theorem done_f5_8105_8162 : f5_8105_8162.accept 5 ⟨⟨30720000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8105_8131 done_f5_8136_8162 (by decide +kernel)
theorem done_f5_7980_8162 : f5_7980_8162.accept 5 ⟨⟨30720000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7980_8099 done_f5_8105_8162 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
