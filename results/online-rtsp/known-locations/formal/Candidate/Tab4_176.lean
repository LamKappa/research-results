import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_22927 : p4_22927.accept 4 ⟨⟨143360000000,148480000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22938 : p4_22938.accept 4 ⟨⟨143360000000,148480000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22927_22953 : f4_22927_22953.accept 4 ⟨⟨143360000000,148480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22927 done_p4_22938 (by decide +kernel)
theorem done_p4_22958 : p4_22958.accept 4 ⟨⟨148480000000,153600000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22927_22966 : f4_22927_22966.accept 4 ⟨⟨143360000000,153600000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22927_22953 done_p4_22958 (by decide +kernel)
theorem done_p4_22973 : p4_22973.accept 4 ⟨⟨143360000000,148480000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22998 : p4_22998.accept 4 ⟨⟨143360000000,148480000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22973_23008 : f4_22973_23008.accept 4 ⟨⟨143360000000,148480000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22973 done_p4_22998 (by decide +kernel)
theorem done_p4_23013 : p4_23013.accept 4 ⟨⟨148480000000,153600000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23028 : p4_23028.accept 4 ⟨⟨148480000000,153600000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23013_23039 : f4_23013_23039.accept 4 ⟨⟨148480000000,153600000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23013 done_p4_23028 (by decide +kernel)
theorem done_f4_22973_23039 : f4_22973_23039.accept 4 ⟨⟨143360000000,153600000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22973_23008 done_f4_23013_23039 (by decide +kernel)
theorem done_f4_22927_23039 : f4_22927_23039.accept 4 ⟨⟨143360000000,153600000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22927_22966 done_f4_22973_23039 (by decide +kernel)
theorem done_p4_23044 : p4_23044.accept 4 ⟨⟨153600000000,163840000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23065 : p4_23065.accept 4 ⟨⟨153600000000,163840000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23044_23086 : f4_23044_23086.accept 4 ⟨⟨153600000000,163840000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23044 done_p4_23065 (by decide +kernel)
theorem done_f4_22927_23086 : f4_22927_23086.accept 4 ⟨⟨143360000000,163840000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22927_23039 done_f4_23044_23086 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
