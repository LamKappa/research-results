import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_2541 : p5_2541.accept 5 ⟨⟨15360000000,17920000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2556 : p5_2556.accept 5 ⟨⟨15360000000,17920000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2541_2567 : f5_2541_2567.accept 5 ⟨⟨15360000000,17920000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2541 done_p5_2556 (by decide +kernel)
theorem done_p5_2572 : p5_2572.accept 5 ⟨⟨17920000000,20480000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2587 : p5_2587.accept 5 ⟨⟨17920000000,20480000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2572_2598 : f5_2572_2598.accept 5 ⟨⟨17920000000,20480000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2572 done_p5_2587 (by decide +kernel)
theorem done_f5_2541_2598 : f5_2541_2598.accept 5 ⟨⟨15360000000,20480000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2541_2567 done_f5_2572_2598 (by decide +kernel)
theorem done_p5_2604 : p5_2604.accept 5 ⟨⟨15360000000,17920000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2619 : p5_2619.accept 5 ⟨⟨15360000000,17920000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2604_2630 : f5_2604_2630.accept 5 ⟨⟨15360000000,17920000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2604 done_p5_2619 (by decide +kernel)
theorem done_p5_2635 : p5_2635.accept 5 ⟨⟨17920000000,20480000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2650 : p5_2650.accept 5 ⟨⟨17920000000,20480000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2635_2661 : f5_2635_2661.accept 5 ⟨⟨17920000000,20480000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2635 done_p5_2650 (by decide +kernel)
theorem done_f5_2604_2661 : f5_2604_2661.accept 5 ⟨⟨15360000000,20480000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2604_2630 done_f5_2635_2661 (by decide +kernel)
theorem done_f5_2541_2661 : f5_2541_2661.accept 5 ⟨⟨15360000000,20480000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2541_2598 done_f5_2604_2661 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
