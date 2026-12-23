import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_22524 : p5_22524.accept 5 ⟨⟨81920000000,87040000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22539 : p5_22539.accept 5 ⟨⟨81920000000,87040000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22524_22550 : f5_22524_22550.accept 5 ⟨⟨81920000000,87040000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22524 done_p5_22539 (by decide +kernel)
theorem done_p5_22555 : p5_22555.accept 5 ⟨⟨87040000000,92160000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22570 : p5_22570.accept 5 ⟨⟨87040000000,92160000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22555_22581 : f5_22555_22581.accept 5 ⟨⟨87040000000,92160000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22555 done_p5_22570 (by decide +kernel)
theorem done_f5_22524_22581 : f5_22524_22581.accept 5 ⟨⟨81920000000,92160000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22524_22550 done_f5_22555_22581 (by decide +kernel)
theorem done_p5_22587 : p5_22587.accept 5 ⟨⟨81920000000,87040000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22602 : p5_22602.accept 5 ⟨⟨81920000000,87040000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22587_22613 : f5_22587_22613.accept 5 ⟨⟨81920000000,87040000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22587 done_p5_22602 (by decide +kernel)
theorem done_p5_22618 : p5_22618.accept 5 ⟨⟨87040000000,92160000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22633 : p5_22633.accept 5 ⟨⟨87040000000,92160000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22618_22644 : f5_22618_22644.accept 5 ⟨⟨87040000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22618 done_p5_22633 (by decide +kernel)
theorem done_f5_22587_22644 : f5_22587_22644.accept 5 ⟨⟨81920000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22587_22613 done_f5_22618_22644 (by decide +kernel)
theorem done_f5_22524_22644 : f5_22524_22644.accept 5 ⟨⟨81920000000,92160000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_22524_22581 done_f5_22587_22644 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
