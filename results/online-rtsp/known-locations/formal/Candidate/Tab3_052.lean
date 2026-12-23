import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_6707 : p3_6707.accept 3 ⟨⟨40960000000,46080000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6720 : p3_6720.accept 3 ⟨⟨40960000000,46080000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6707_6737 : f3_6707_6737.accept 3 ⟨⟨40960000000,46080000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6707 done_p3_6720 (by decide +kernel)
theorem done_p3_6741 : p3_6741.accept 3 ⟨⟨46080000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6707_6762 : f3_6707_6762.accept 3 ⟨⟨40960000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6707_6737 done_p3_6741 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
