import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_14038 : p3_14038.accept 3 ⟨⟨40960000000,46080000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14052 : p3_14052.accept 3 ⟨⟨46080000000,51200000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14038_14072 : f3_14038_14072.accept 3 ⟨⟨40960000000,51200000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14038 done_p3_14052 (by decide +kernel)
theorem done_p3_14076 : p3_14076.accept 3 ⟨⟨40960000000,46080000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14097 : p3_14097.accept 3 ⟨⟨46080000000,51200000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14076_14109 : f3_14076_14109.accept 3 ⟨⟨40960000000,51200000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14076 done_p3_14097 (by decide +kernel)
theorem done_f3_14038_14109 : f3_14038_14109.accept 3 ⟨⟨40960000000,51200000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14038_14072 done_f3_14076_14109 (by decide +kernel)
theorem done_p3_14114 : p3_14114.accept 3 ⟨⟨51200000000,61440000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14131 : p3_14131.accept 3 ⟨⟨51200000000,61440000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14114_14142 : f3_14114_14142.accept 3 ⟨⟨51200000000,61440000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14114 done_p3_14131 (by decide +kernel)
theorem done_f3_14038_14142 : f3_14038_14142.accept 3 ⟨⟨40960000000,61440000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14038_14109 done_f3_14114_14142 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
