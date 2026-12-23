import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_16530 : p5_16530.accept 5 ⟨⟨61440000000,66560000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16545 : p5_16545.accept 5 ⟨⟨61440000000,66560000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16530_16556 : f5_16530_16556.accept 5 ⟨⟨61440000000,66560000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16530 done_p5_16545 (by decide +kernel)
theorem done_p5_16561 : p5_16561.accept 5 ⟨⟨66560000000,71680000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16576 : p5_16576.accept 5 ⟨⟨66560000000,71680000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16561_16587 : f5_16561_16587.accept 5 ⟨⟨66560000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16561 done_p5_16576 (by decide +kernel)
theorem done_f5_16530_16587 : f5_16530_16587.accept 5 ⟨⟨61440000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16530_16556 done_f5_16561_16587 (by decide +kernel)
theorem done_p5_16593 : p5_16593.accept 5 ⟨⟨61440000000,66560000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16608 : p5_16608.accept 5 ⟨⟨61440000000,66560000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16593_16619 : f5_16593_16619.accept 5 ⟨⟨61440000000,66560000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16593 done_p5_16608 (by decide +kernel)
theorem done_p5_16624 : p5_16624.accept 5 ⟨⟨66560000000,71680000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16639 : p5_16639.accept 5 ⟨⟨66560000000,71680000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16624_16650 : f5_16624_16650.accept 5 ⟨⟨66560000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16624 done_p5_16639 (by decide +kernel)
theorem done_f5_16593_16650 : f5_16593_16650.accept 5 ⟨⟨61440000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16593_16619 done_f5_16624_16650 (by decide +kernel)
theorem done_f5_16530_16650 : f5_16530_16650.accept 5 ⟨⟨61440000000,71680000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_16530_16587 done_f5_16593_16650 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
