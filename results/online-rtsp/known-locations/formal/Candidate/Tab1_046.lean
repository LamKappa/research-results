import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_5448 : p1_5448.accept 1 ⟨⟨20480000000,25600000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5465 : p1_5465.accept 1 ⟨⟨25600000000,30720000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5448_5474 : f1_5448_5474.accept 1 ⟨⟨20480000000,30720000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5448 done_p1_5465 (by decide +kernel)
theorem done_p1_5479 : p1_5479.accept 1 ⟨⟨20480000000,30720000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5448_5501 : f1_5448_5501.accept 1 ⟨⟨20480000000,30720000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5448_5474 done_p1_5479 (by decide +kernel)
theorem done_p1_5507 : p1_5507.accept 1 ⟨⟨30720000000,35840000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5520 : p1_5520.accept 1 ⟨⟨35840000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5507_5531 : f1_5507_5531.accept 1 ⟨⟨30720000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5507 done_p1_5520 (by decide +kernel)
theorem done_p1_5536 : p1_5536.accept 1 ⟨⟨30720000000,40960000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5507_5558 : f1_5507_5558.accept 1 ⟨⟨30720000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5507_5531 done_p1_5536 (by decide +kernel)
theorem done_f1_5448_5558 : f1_5448_5558.accept 1 ⟨⟨20480000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5448_5501 done_f1_5507_5558 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
