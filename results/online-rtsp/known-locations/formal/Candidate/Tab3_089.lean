import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_11463 : p3_11463.accept 3 ⟨⟨40960000000,46080000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11490 : p3_11490.accept 3 ⟨⟨40960000000,46080000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11463_11501 : f3_11463_11501.accept 3 ⟨⟨40960000000,46080000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11463 done_p3_11490 (by decide +kernel)
theorem done_p3_11507 : p3_11507.accept 3 ⟨⟨46080000000,51200000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11531 : p3_11531.accept 3 ⟨⟨46080000000,48640000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11553 : p3_11553.accept 3 ⟨⟨48640000000,51200000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11531_11564 : f3_11531_11564.accept 3 ⟨⟨46080000000,51200000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11531 done_p3_11553 (by decide +kernel)
theorem done_f3_11507_11564 : f3_11507_11564.accept 3 ⟨⟨46080000000,51200000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11507 done_f3_11531_11564 (by decide +kernel)
theorem done_f3_11463_11564 : f3_11463_11564.accept 3 ⟨⟨40960000000,51200000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11463_11501 done_f3_11507_11564 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
