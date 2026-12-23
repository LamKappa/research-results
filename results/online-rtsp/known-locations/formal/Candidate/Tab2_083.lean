import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_9440 : p2_9440.accept 2 ⟨⟨122880000000,133120000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9464 : p2_9464.accept 2 ⟨⟨122880000000,133120000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9440_9478 : f2_9440_9478.accept 2 ⟨⟨122880000000,133120000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9440 done_p2_9464 (by decide +kernel)
theorem done_p2_9483 : p2_9483.accept 2 ⟨⟨133120000000,143360000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9440_9497 : f2_9440_9497.accept 2 ⟨⟨122880000000,143360000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9440_9478 done_p2_9483 (by decide +kernel)
theorem done_p2_9503 : p2_9503.accept 2 ⟨⟨122880000000,133120000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9518 : p2_9518.accept 2 ⟨⟨122880000000,133120000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9503_9529 : f2_9503_9529.accept 2 ⟨⟨122880000000,133120000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9503 done_p2_9518 (by decide +kernel)
theorem done_p2_9534 : p2_9534.accept 2 ⟨⟨133120000000,143360000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9503_9548 : f2_9503_9548.accept 2 ⟨⟨122880000000,143360000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9503_9529 done_p2_9534 (by decide +kernel)
theorem done_f2_9440_9548 : f2_9440_9548.accept 2 ⟨⟨122880000000,143360000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9440_9497 done_f2_9503_9548 (by decide +kernel)
theorem done_p2_9553 : p2_9553.accept 2 ⟨⟨143360000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9440_9567 : f2_9440_9567.accept 2 ⟨⟨122880000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9440_9548 done_p2_9553 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
