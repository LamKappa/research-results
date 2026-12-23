import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_2051 : p1_2051.accept 1 ⟨⟨10240000000,15360000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2066 : p1_2066.accept 1 ⟨⟨10240000000,15360000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2051_2077 : f1_2051_2077.accept 1 ⟨⟨10240000000,15360000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2051 done_p1_2066 (by decide +kernel)
theorem done_p1_2081 : p1_2081.accept 1 ⟨⟨15360000000,20480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2051_2104 : f1_2051_2104.accept 1 ⟨⟨10240000000,20480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2051_2077 done_p1_2081 (by decide +kernel)
theorem done_p1_2110 : p1_2110.accept 1 ⟨⟨10240000000,15360000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2125 : p1_2125.accept 1 ⟨⟨10240000000,15360000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2110_2136 : f1_2110_2136.accept 1 ⟨⟨10240000000,15360000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2110 done_p1_2125 (by decide +kernel)
theorem done_p1_2141 : p1_2141.accept 1 ⟨⟨15360000000,20480000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2156 : p1_2156.accept 1 ⟨⟨15360000000,20480000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2141_2167 : f1_2141_2167.accept 1 ⟨⟨15360000000,20480000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2141 done_p1_2156 (by decide +kernel)
theorem done_f1_2110_2167 : f1_2110_2167.accept 1 ⟨⟨10240000000,20480000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2110_2136 done_f1_2141_2167 (by decide +kernel)
theorem done_f1_2051_2167 : f1_2051_2167.accept 1 ⟨⟨10240000000,20480000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2051_2104 done_f1_2110_2167 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
