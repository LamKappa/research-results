import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20513 : p3_20513.accept 3 ⟨⟨143360000000,163840000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20540 : p3_20540.accept 3 ⟨⟨143360000000,153600000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20561 : p3_20561.accept 3 ⟨⟨153600000000,163840000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20540_20565 : f3_20540_20565.accept 3 ⟨⟨143360000000,163840000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20540 done_p3_20561 (by decide +kernel)
theorem done_f3_20513_20565 : f3_20513_20565.accept 3 ⟨⟨143360000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20513 done_f3_20540_20565 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
