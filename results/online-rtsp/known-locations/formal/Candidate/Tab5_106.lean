import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_13557 : p5_13557.accept 5 ⟨⟨40960000000,43520000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13572 : p5_13572.accept 5 ⟨⟨40960000000,43520000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13557_13581 : f5_13557_13581.accept 5 ⟨⟨40960000000,43520000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13557 done_p5_13572 (by decide +kernel)
theorem done_p5_13586 : p5_13586.accept 5 ⟨⟨43520000000,46080000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13601 : p5_13601.accept 5 ⟨⟨43520000000,46080000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13586_13612 : f5_13586_13612.accept 5 ⟨⟨43520000000,46080000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13586 done_p5_13601 (by decide +kernel)
theorem done_f5_13557_13612 : f5_13557_13612.accept 5 ⟨⟨40960000000,46080000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13557_13581 done_f5_13586_13612 (by decide +kernel)
theorem done_p5_13617 : p5_13617.accept 5 ⟨⟨40960000000,43520000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13633 : p5_13633.accept 5 ⟨⟨43520000000,46080000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13617_13651 : f5_13617_13651.accept 5 ⟨⟨40960000000,46080000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_13617 done_p5_13633 (by decide +kernel)
theorem done_f5_13557_13651 : f5_13557_13651.accept 5 ⟨⟨40960000000,46080000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_13557_13612 done_f5_13617_13651 (by decide +kernel)
theorem done_p5_13658 : p5_13658.accept 5 ⟨⟨46080000000,48640000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13678 : p5_13678.accept 5 ⟨⟨48640000000,51200000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13658_13683 : f5_13658_13683.accept 5 ⟨⟨46080000000,51200000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_13658 done_p5_13678 (by decide +kernel)
theorem done_p5_13688 : p5_13688.accept 5 ⟨⟨46080000000,51200000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13658_13708 : f5_13658_13708.accept 5 ⟨⟨46080000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_13658_13683 done_p5_13688 (by decide +kernel)
theorem done_f5_13557_13708 : f5_13557_13708.accept 5 ⟨⟨40960000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13557_13651 done_f5_13658_13708 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
