import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4796 : p5_4796.accept 5 ⟨⟨30720000000,35840000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4807 : p5_4807.accept 5 ⟨⟨30720000000,35840000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4796_4820 : f5_4796_4820.accept 5 ⟨⟨30720000000,35840000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4796 done_p5_4807 (by decide +kernel)
theorem done_p5_4824 : p5_4824.accept 5 ⟨⟨35840000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4796_4835 : f5_4796_4835.accept 5 ⟨⟨30720000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4796_4820 done_p5_4824 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
