import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8548 : p2_8548.accept 2 ⟨⟨81920000000,87040000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8563 : p2_8563.accept 2 ⟨⟨81920000000,87040000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8548_8574 : f2_8548_8574.accept 2 ⟨⟨81920000000,87040000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8548 done_p2_8563 (by decide +kernel)
theorem done_p2_8577 : p2_8577.accept 2 ⟨⟨87040000000,92160000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8548_8581 : f2_8548_8581.accept 2 ⟨⟨81920000000,92160000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8548_8574 done_p2_8577 (by decide +kernel)
theorem done_p2_8587 : p2_8587.accept 2 ⟨⟨81920000000,87040000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8610 : p2_8610.accept 2 ⟨⟨87040000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8587_8628 : f2_8587_8628.accept 2 ⟨⟨81920000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8587 done_p2_8610 (by decide +kernel)
theorem done_f2_8548_8628 : f2_8548_8628.accept 2 ⟨⟨81920000000,92160000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8548_8581 done_f2_8587_8628 (by decide +kernel)
theorem done_p2_8633 : p2_8633.accept 2 ⟨⟨92160000000,102400000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8648 : p2_8648.accept 2 ⟨⟨92160000000,102400000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8633_8659 : f2_8633_8659.accept 2 ⟨⟨92160000000,102400000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8633 done_p2_8648 (by decide +kernel)
theorem done_f2_8548_8659 : f2_8548_8659.accept 2 ⟨⟨81920000000,102400000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8548_8628 done_f2_8633_8659 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
