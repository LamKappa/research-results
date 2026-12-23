import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_3543 : p5_3543.accept 5 ⟨⟨10240000000,15360000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3558 : p5_3558.accept 5 ⟨⟨10240000000,15360000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3543_3569 : f5_3543_3569.accept 5 ⟨⟨10240000000,15360000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3543 done_p5_3558 (by decide +kernel)
theorem done_p5_3574 : p5_3574.accept 5 ⟨⟨15360000000,20480000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3589 : p5_3589.accept 5 ⟨⟨15360000000,20480000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3574_3600 : f5_3574_3600.accept 5 ⟨⟨15360000000,20480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3574 done_p5_3589 (by decide +kernel)
theorem done_f5_3543_3600 : f5_3543_3600.accept 5 ⟨⟨10240000000,20480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3543_3569 done_f5_3574_3600 (by decide +kernel)
theorem done_p5_3606 : p5_3606.accept 5 ⟨⟨10240000000,15360000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3621 : p5_3621.accept 5 ⟨⟨10240000000,15360000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3606_3632 : f5_3606_3632.accept 5 ⟨⟨10240000000,15360000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3606 done_p5_3621 (by decide +kernel)
theorem done_p5_3637 : p5_3637.accept 5 ⟨⟨15360000000,20480000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3652 : p5_3652.accept 5 ⟨⟨15360000000,20480000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3637_3663 : f5_3637_3663.accept 5 ⟨⟨15360000000,20480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3637 done_p5_3652 (by decide +kernel)
theorem done_f5_3606_3663 : f5_3606_3663.accept 5 ⟨⟨10240000000,20480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3606_3632 done_f5_3637_3663 (by decide +kernel)
theorem done_f5_3543_3663 : f5_3543_3663.accept 5 ⟨⟨10240000000,20480000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_3543_3600 done_f5_3606_3663 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
