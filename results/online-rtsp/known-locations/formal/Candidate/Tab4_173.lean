import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_22594 : p4_22594.accept 4 ⟨⟨133120000000,135680000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22611 : p4_22611.accept 4 ⟨⟨135680000000,138240000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22594_22621 : f4_22594_22621.accept 4 ⟨⟨133120000000,138240000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_22594 done_p4_22611 (by decide +kernel)
theorem done_p4_22626 : p4_22626.accept 4 ⟨⟨133120000000,138240000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22594_22642 : f4_22594_22642.accept 4 ⟨⟨133120000000,138240000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22594_22621 done_p4_22626 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
