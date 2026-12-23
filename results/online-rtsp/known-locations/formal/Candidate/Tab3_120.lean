import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_15375 : p3_15375.accept 3 ⟨⟨81920000000,92160000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15394 : p3_15394.accept 3 ⟨⟨81920000000,87040000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15413 : p3_15413.accept 3 ⟨⟨87040000000,92160000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15438 : p3_15438.accept 3 ⟨⟨87040000000,92160000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15413_15453 : f3_15413_15453.accept 3 ⟨⟨87040000000,92160000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15413 done_p3_15438 (by decide +kernel)
theorem done_f3_15394_15453 : f3_15394_15453.accept 3 ⟨⟨81920000000,92160000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15394 done_f3_15413_15453 (by decide +kernel)
theorem done_f3_15375_15453 : f3_15375_15453.accept 3 ⟨⟨81920000000,92160000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15375 done_f3_15394_15453 (by decide +kernel)
theorem done_p3_15459 : p3_15459.accept 3 ⟨⟨92160000000,97280000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15478 : p3_15478.accept 3 ⟨⟨97280000000,102400000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15459_15489 : f3_15459_15489.accept 3 ⟨⟨92160000000,102400000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15459 done_p3_15478 (by decide +kernel)
theorem done_p3_15496 : p3_15496.accept 3 ⟨⟨92160000000,97280000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15518 : p3_15518.accept 3 ⟨⟨92160000000,97280000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15496_15529 : f3_15496_15529.accept 3 ⟨⟨92160000000,97280000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15496 done_p3_15518 (by decide +kernel)
theorem done_p3_15535 : p3_15535.accept 3 ⟨⟨97280000000,102400000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15551 : p3_15551.accept 3 ⟨⟨97280000000,102400000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15535_15560 : f3_15535_15560.accept 3 ⟨⟨97280000000,102400000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15535 done_p3_15551 (by decide +kernel)
theorem done_f3_15496_15560 : f3_15496_15560.accept 3 ⟨⟨92160000000,102400000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15496_15529 done_f3_15535_15560 (by decide +kernel)
theorem done_f3_15459_15560 : f3_15459_15560.accept 3 ⟨⟨92160000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15459_15489 done_f3_15496_15560 (by decide +kernel)
theorem done_f3_15375_15560 : f3_15375_15560.accept 3 ⟨⟨81920000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15375_15453 done_f3_15459_15560 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
