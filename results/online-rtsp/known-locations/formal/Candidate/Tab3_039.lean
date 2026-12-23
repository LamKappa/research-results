import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5005 : p3_5005.accept 3 ⟨⟨20480000000,25600000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5020 : p3_5020.accept 3 ⟨⟨20480000000,25600000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5005_5031 : f3_5005_5031.accept 3 ⟨⟨20480000000,25600000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5005 done_p3_5020 (by decide +kernel)
theorem done_p3_5036 : p3_5036.accept 3 ⟨⟨25600000000,30720000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5051 : p3_5051.accept 3 ⟨⟨25600000000,30720000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5036_5062 : f3_5036_5062.accept 3 ⟨⟨25600000000,30720000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5036 done_p3_5051 (by decide +kernel)
theorem done_f3_5005_5062 : f3_5005_5062.accept 3 ⟨⟨20480000000,30720000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5005_5031 done_f3_5036_5062 (by decide +kernel)
theorem done_p3_5068 : p3_5068.accept 3 ⟨⟨20480000000,25600000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5083 : p3_5083.accept 3 ⟨⟨20480000000,25600000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5068_5094 : f3_5068_5094.accept 3 ⟨⟨20480000000,25600000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5068 done_p3_5083 (by decide +kernel)
theorem done_p3_5099 : p3_5099.accept 3 ⟨⟨25600000000,30720000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5114 : p3_5114.accept 3 ⟨⟨25600000000,30720000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5099_5125 : f3_5099_5125.accept 3 ⟨⟨25600000000,30720000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5099 done_p3_5114 (by decide +kernel)
theorem done_f3_5068_5125 : f3_5068_5125.accept 3 ⟨⟨20480000000,30720000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5068_5094 done_f3_5099_5125 (by decide +kernel)
theorem done_f3_5005_5125 : f3_5005_5125.accept 3 ⟨⟨20480000000,30720000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5005_5062 done_f3_5068_5125 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
