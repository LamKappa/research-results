import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_18913 : p3_18913.accept 3 ⟨⟨81920000000,87040000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18938 : p3_18938.accept 3 ⟨⟨87040000000,92160000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18953 : p3_18953.accept 3 ⟨⟨87040000000,92160000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18938_18966 : f3_18938_18966.accept 3 ⟨⟨87040000000,92160000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18938 done_p3_18953 (by decide +kernel)
theorem done_f3_18913_18966 : f3_18913_18966.accept 3 ⟨⟨81920000000,92160000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18913 done_f3_18938_18966 (by decide +kernel)
theorem done_p3_18971 : p3_18971.accept 3 ⟨⟨81920000000,87040000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18983 : p3_18983.accept 3 ⟨⟨87040000000,92160000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19000 : p3_19000.accept 3 ⟨⟨87040000000,92160000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18983_19007 : f3_18983_19007.accept 3 ⟨⟨87040000000,92160000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18983 done_p3_19000 (by decide +kernel)
theorem done_f3_18971_19007 : f3_18971_19007.accept 3 ⟨⟨81920000000,92160000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18971 done_f3_18983_19007 (by decide +kernel)
theorem done_f3_18913_19007 : f3_18913_19007.accept 3 ⟨⟨81920000000,92160000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18913_18966 done_f3_18971_19007 (by decide +kernel)
theorem done_p3_19013 : p3_19013.accept 3 ⟨⟨92160000000,97280000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19031 : p3_19031.accept 3 ⟨⟨97280000000,102400000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19013_19037 : f3_19013_19037.accept 3 ⟨⟨92160000000,102400000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19013 done_p3_19031 (by decide +kernel)
theorem done_p3_19043 : p3_19043.accept 3 ⟨⟨92160000000,97280000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19057 : p3_19057.accept 3 ⟨⟨92160000000,97280000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19043_19071 : f3_19043_19071.accept 3 ⟨⟨92160000000,97280000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19043 done_p3_19057 (by decide +kernel)
theorem done_p3_19075 : p3_19075.accept 3 ⟨⟨97280000000,102400000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19043_19088 : f3_19043_19088.accept 3 ⟨⟨92160000000,102400000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19043_19071 done_p3_19075 (by decide +kernel)
theorem done_f3_19013_19088 : f3_19013_19088.accept 3 ⟨⟨92160000000,102400000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19013_19037 done_f3_19043_19088 (by decide +kernel)
theorem done_f3_18913_19088 : f3_18913_19088.accept 3 ⟨⟨81920000000,102400000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18913_19007 done_f3_19013_19088 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
