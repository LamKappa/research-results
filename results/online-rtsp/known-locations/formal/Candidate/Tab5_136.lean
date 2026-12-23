import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17427 : p5_17427.accept 5 ⟨⟨71680000000,76800000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17442 : p5_17442.accept 5 ⟨⟨71680000000,76800000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17427_17453 : f5_17427_17453.accept 5 ⟨⟨71680000000,76800000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17427 done_p5_17442 (by decide +kernel)
theorem done_p5_17458 : p5_17458.accept 5 ⟨⟨76800000000,81920000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17473 : p5_17473.accept 5 ⟨⟨76800000000,81920000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17458_17482 : f5_17458_17482.accept 5 ⟨⟨76800000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17458 done_p5_17473 (by decide +kernel)
theorem done_f5_17427_17482 : f5_17427_17482.accept 5 ⟨⟨71680000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17427_17453 done_f5_17458_17482 (by decide +kernel)
theorem done_p5_17488 : p5_17488.accept 5 ⟨⟨71680000000,76800000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17503 : p5_17503.accept 5 ⟨⟨71680000000,76800000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17488_17514 : f5_17488_17514.accept 5 ⟨⟨71680000000,76800000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17488 done_p5_17503 (by decide +kernel)
theorem done_p5_17519 : p5_17519.accept 5 ⟨⟨76800000000,81920000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17534 : p5_17534.accept 5 ⟨⟨76800000000,81920000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17519_17545 : f5_17519_17545.accept 5 ⟨⟨76800000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17519 done_p5_17534 (by decide +kernel)
theorem done_f5_17488_17545 : f5_17488_17545.accept 5 ⟨⟨71680000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17488_17514 done_f5_17519_17545 (by decide +kernel)
theorem done_f5_17427_17545 : f5_17427_17545.accept 5 ⟨⟨71680000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17427_17482 done_f5_17488_17545 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
