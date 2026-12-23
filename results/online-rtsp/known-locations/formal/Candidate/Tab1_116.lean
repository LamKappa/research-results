import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_14089 : p1_14089.accept 1 ⟨⟨102400000000,112640000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14113 : p1_14113.accept 1 ⟨⟨102400000000,112640000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14089_14136 : f1_14089_14136.accept 1 ⟨⟨102400000000,112640000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14089 done_p1_14113 (by decide +kernel)
theorem done_p1_14140 : p1_14140.accept 1 ⟨⟨112640000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14089_14155 : f1_14089_14155.accept 1 ⟨⟨102400000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14089_14136 done_p1_14140 (by decide +kernel)
theorem done_p1_14160 : p1_14160.accept 1 ⟨⟨102400000000,112640000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_14176 : p1_14176.accept 1 ⟨⟨102400000000,112640000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14160_14185 : f1_14160_14185.accept 1 ⟨⟨102400000000,112640000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_14160 done_p1_14176 (by decide +kernel)
theorem done_p1_14190 : p1_14190.accept 1 ⟨⟨112640000000,122880000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_14160_14208 : f1_14160_14208.accept 1 ⟨⟨102400000000,122880000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14160_14185 done_p1_14190 (by decide +kernel)
theorem done_f1_14089_14208 : f1_14089_14208.accept 1 ⟨⟨102400000000,122880000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_14089_14155 done_f1_14160_14208 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
