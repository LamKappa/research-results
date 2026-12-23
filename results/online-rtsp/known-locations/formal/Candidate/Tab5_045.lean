import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_5569 : p5_5569.accept 5 ⟨⟨35840000000,38400000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5585 : p5_5585.accept 5 ⟨⟨38400000000,40960000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5569_5593 : f5_5569_5593.accept 5 ⟨⟨35840000000,40960000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_5569 done_p5_5585 (by decide +kernel)
theorem done_p5_5599 : p5_5599.accept 5 ⟨⟨35840000000,38400000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5614 : p5_5614.accept 5 ⟨⟨35840000000,38400000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5599_5625 : f5_5599_5625.accept 5 ⟨⟨35840000000,38400000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5599 done_p5_5614 (by decide +kernel)
theorem done_p5_5629 : p5_5629.accept 5 ⟨⟨38400000000,40960000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5599_5650 : f5_5599_5650.accept 5 ⟨⟨35840000000,40960000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5599_5625 done_p5_5629 (by decide +kernel)
theorem done_f5_5569_5650 : f5_5569_5650.accept 5 ⟨⟨35840000000,40960000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_5569_5593 done_f5_5599_5650 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
