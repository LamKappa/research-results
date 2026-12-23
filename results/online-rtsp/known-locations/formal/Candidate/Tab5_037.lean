import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4613 : p5_4613.accept 5 ⟨⟨20480000000,23040000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4626 : p5_4626.accept 5 ⟨⟨20480000000,23040000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4613_4641 : f5_4613_4641.accept 5 ⟨⟨20480000000,23040000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4613 done_p5_4626 (by decide +kernel)
theorem done_p5_4645 : p5_4645.accept 5 ⟨⟨23040000000,25600000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4613_4658 : f5_4613_4658.accept 5 ⟨⟨20480000000,25600000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4613_4641 done_p5_4645 (by decide +kernel)
theorem done_p5_4664 : p5_4664.accept 5 ⟨⟨20480000000,23040000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4681 : p5_4681.accept 5 ⟨⟨20480000000,23040000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4664_4692 : f5_4664_4692.accept 5 ⟨⟨20480000000,23040000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4664 done_p5_4681 (by decide +kernel)
theorem done_p5_4697 : p5_4697.accept 5 ⟨⟨23040000000,25600000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4712 : p5_4712.accept 5 ⟨⟨23040000000,25600000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4697_4723 : f5_4697_4723.accept 5 ⟨⟨23040000000,25600000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4697 done_p5_4712 (by decide +kernel)
theorem done_f5_4664_4723 : f5_4664_4723.accept 5 ⟨⟨20480000000,25600000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4664_4692 done_f5_4697_4723 (by decide +kernel)
theorem done_f5_4613_4723 : f5_4613_4723.accept 5 ⟨⟨20480000000,25600000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4613_4658 done_f5_4664_4723 (by decide +kernel)
theorem done_p5_4728 : p5_4728.accept 5 ⟨⟨25600000000,30720000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4747 : p5_4747.accept 5 ⟨⟨25600000000,28160000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4760 : p5_4760.accept 5 ⟨⟨25600000000,28160000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4747_4771 : f5_4747_4771.accept 5 ⟨⟨25600000000,28160000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4747 done_p5_4760 (by decide +kernel)
theorem done_p5_4775 : p5_4775.accept 5 ⟨⟨28160000000,30720000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4747_4790 : f5_4747_4790.accept 5 ⟨⟨25600000000,30720000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4747_4771 done_p5_4775 (by decide +kernel)
theorem done_f5_4728_4790 : f5_4728_4790.accept 5 ⟨⟨25600000000,30720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4728 done_f5_4747_4790 (by decide +kernel)
theorem done_f5_4613_4790 : f5_4613_4790.accept 5 ⟨⟨20480000000,30720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4613_4723 done_f5_4728_4790 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
