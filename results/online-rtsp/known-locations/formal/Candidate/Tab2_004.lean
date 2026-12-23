import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_527 : p2_527.accept 2 ⟨⟨40960000000,51200000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_542 : p2_542.accept 2 ⟨⟨51200000000,61440000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_567 : p2_567.accept 2 ⟨⟨51200000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_542_580 : f2_542_580.accept 2 ⟨⟨51200000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_542 done_p2_567 (by decide +kernel)
theorem done_f2_527_580 : f2_527_580.accept 2 ⟨⟨40960000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_527 done_f2_542_580 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
