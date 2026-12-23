import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_10504 : p5_10504.accept 5 ⟨⟨40960000000,51200000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10524 : p5_10524.accept 5 ⟨⟨51200000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10504_10528 : f5_10504_10528.accept 5 ⟨⟨40960000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_10504 done_p5_10524 (by decide +kernel)
theorem done_p5_10533 : p5_10533.accept 5 ⟨⟨40960000000,51200000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10550 : p5_10550.accept 5 ⟨⟨51200000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10533_10559 : f5_10533_10559.accept 5 ⟨⟨40960000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_10533 done_p5_10550 (by decide +kernel)
theorem done_f5_10504_10559 : f5_10504_10559.accept 5 ⟨⟨40960000000,61440000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_10504_10528 done_f5_10533_10559 (by decide +kernel)
theorem done_p5_10564 : p5_10564.accept 5 ⟨⟨61440000000,81920000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10579 : p5_10579.accept 5 ⟨⟨61440000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10564_10598 : f5_10564_10598.accept 5 ⟨⟨61440000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10564 done_p5_10579 (by decide +kernel)
theorem done_f5_10504_10598 : f5_10504_10598.accept 5 ⟨⟨40960000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10504_10559 done_f5_10564_10598 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
