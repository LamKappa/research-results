import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9629 : p1_9629.accept 1 ⟨⟨40960000000,46080000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9644 : p1_9644.accept 1 ⟨⟨46080000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9629_9653 : f1_9629_9653.accept 1 ⟨⟨40960000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9629 done_p1_9644 (by decide +kernel)
theorem done_p1_9658 : p1_9658.accept 1 ⟨⟨40960000000,51200000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9629_9680 : f1_9629_9680.accept 1 ⟨⟨40960000000,51200000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9629_9653 done_p1_9658 (by decide +kernel)
theorem done_p1_9686 : p1_9686.accept 1 ⟨⟨51200000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9712 : p1_9712.accept 1 ⟨⟨51200000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9686_9725 : f1_9686_9725.accept 1 ⟨⟨51200000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9686 done_p1_9712 (by decide +kernel)
theorem done_f1_9629_9725 : f1_9629_9725.accept 1 ⟨⟨40960000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9629_9680 done_f1_9686_9725 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
