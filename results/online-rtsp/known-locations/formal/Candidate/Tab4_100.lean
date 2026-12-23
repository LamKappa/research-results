import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12989 : p4_12989.accept 4 ⟨⟨143360000000,148480000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12996 : p4_12996.accept 4 ⟨⟨148480000000,153600000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13021 : p4_13021.accept 4 ⟨⟨148480000000,153600000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12996_13022 : f4_12996_13022.accept 4 ⟨⟨148480000000,153600000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12996 done_p4_13021 (by decide +kernel)
theorem done_f4_12989_13022 : f4_12989_13022.accept 4 ⟨⟨143360000000,153600000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12989 done_f4_12996_13022 (by decide +kernel)
theorem done_p4_13026 : p4_13026.accept 4 ⟨⟨143360000000,153600000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12989_13037 : f4_12989_13037.accept 4 ⟨⟨143360000000,153600000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12989_13022 done_p4_13026 (by decide +kernel)
theorem done_p4_13042 : p4_13042.accept 4 ⟨⟨153600000000,163840000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12989_13050 : f4_12989_13050.accept 4 ⟨⟨143360000000,163840000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12989_13037 done_p4_13042 (by decide +kernel)
theorem done_p4_13056 : p4_13056.accept 4 ⟨⟨143360000000,153600000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13080 : p4_13080.accept 4 ⟨⟨153600000000,163840000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13056_13089 : f4_13056_13089.accept 4 ⟨⟨143360000000,163840000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13056 done_p4_13080 (by decide +kernel)
theorem done_f4_12989_13089 : f4_12989_13089.accept 4 ⟨⟨143360000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12989_13050 done_f4_13056_13089 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
