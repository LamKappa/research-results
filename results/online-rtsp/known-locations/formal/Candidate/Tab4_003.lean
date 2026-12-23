import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_493 : p4_493.accept 4 ⟨⟨20480000000,30720000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_514 : p4_514.accept 4 ⟨⟨30720000000,35840000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_525 : p4_525.accept 4 ⟨⟨35840000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_514_541 : f4_514_541.accept 4 ⟨⟨30720000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_514 done_p4_525 (by decide +kernel)
theorem done_p4_545 : p4_545.accept 4 ⟨⟨30720000000,35840000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_564 : p4_564.accept 4 ⟨⟨35840000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_545_580 : f4_545_580.accept 4 ⟨⟨30720000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_545 done_p4_564 (by decide +kernel)
theorem done_f4_514_580 : f4_514_580.accept 4 ⟨⟨30720000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_514_541 done_f4_545_580 (by decide +kernel)
theorem done_f4_493_580 : f4_493_580.accept 4 ⟨⟨20480000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_493 done_f4_514_580 (by decide +kernel)
theorem done_p4_584 : p4_584.accept 4 ⟨⟨20480000000,30720000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_605 : p4_605.accept 4 ⟨⟨30720000000,35840000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_624 : p4_624.accept 4 ⟨⟨35840000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_605_632 : f4_605_632.accept 4 ⟨⟨30720000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_605 done_p4_624 (by decide +kernel)
theorem done_p4_636 : p4_636.accept 4 ⟨⟨30720000000,35840000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_655 : p4_655.accept 4 ⟨⟨35840000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_636_665 : f4_636_665.accept 4 ⟨⟨30720000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_636 done_p4_655 (by decide +kernel)
theorem done_f4_605_665 : f4_605_665.accept 4 ⟨⟨30720000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_605_632 done_f4_636_665 (by decide +kernel)
theorem done_f4_584_665 : f4_584_665.accept 4 ⟨⟨20480000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_584 done_f4_605_665 (by decide +kernel)
theorem done_f4_493_665 : f4_493_665.accept 4 ⟨⟨20480000000,40960000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_493_580 done_f4_584_665 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
