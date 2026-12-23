import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_18053 : p5_18053.accept 5 ⟨⟨40960000000,46080000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18068 : p5_18068.accept 5 ⟨⟨40960000000,46080000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18053_18079 : f5_18053_18079.accept 5 ⟨⟨40960000000,46080000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18053 done_p5_18068 (by decide +kernel)
theorem done_p5_18084 : p5_18084.accept 5 ⟨⟨46080000000,51200000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18099 : p5_18099.accept 5 ⟨⟨46080000000,51200000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18084_18108 : f5_18084_18108.accept 5 ⟨⟨46080000000,51200000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18084 done_p5_18099 (by decide +kernel)
theorem done_f5_18053_18108 : f5_18053_18108.accept 5 ⟨⟨40960000000,51200000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18053_18079 done_f5_18084_18108 (by decide +kernel)
theorem done_p5_18114 : p5_18114.accept 5 ⟨⟨40960000000,46080000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18129 : p5_18129.accept 5 ⟨⟨40960000000,46080000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18114_18138 : f5_18114_18138.accept 5 ⟨⟨40960000000,46080000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18114 done_p5_18129 (by decide +kernel)
theorem done_p5_18142 : p5_18142.accept 5 ⟨⟨46080000000,51200000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18156 : p5_18156.accept 5 ⟨⟨46080000000,51200000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18142_18167 : f5_18142_18167.accept 5 ⟨⟨46080000000,51200000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18142 done_p5_18156 (by decide +kernel)
theorem done_f5_18114_18167 : f5_18114_18167.accept 5 ⟨⟨40960000000,51200000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18114_18138 done_f5_18142_18167 (by decide +kernel)
theorem done_f5_18053_18167 : f5_18053_18167.accept 5 ⟨⟨40960000000,51200000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_18053_18108 done_f5_18114_18167 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
