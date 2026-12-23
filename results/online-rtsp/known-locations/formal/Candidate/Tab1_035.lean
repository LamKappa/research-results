import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4173 : p1_4173.accept 1 ⟨⟨35840000000,38400000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4198 : p1_4198.accept 1 ⟨⟨38400000000,40960000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4173_4205 : f1_4173_4205.accept 1 ⟨⟨35840000000,40960000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_4173 done_p1_4198 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
