import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14612 : p4_14612.accept 4 ⟨⟨87040000000,89600000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14626 : p4_14626.accept 4 ⟨⟨89600000000,92160000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14612_14638 : f4_14612_14638.accept 4 ⟨⟨87040000000,92160000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14612 done_p4_14626 (by decide +kernel)
theorem done_p4_14643 : p4_14643.accept 4 ⟨⟨87040000000,89600000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14655 : p4_14655.accept 4 ⟨⟨89600000000,92160000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14643_14667 : f4_14643_14667.accept 4 ⟨⟨87040000000,92160000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14643 done_p4_14655 (by decide +kernel)
theorem done_f4_14612_14667 : f4_14612_14667.accept 4 ⟨⟨87040000000,92160000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14612_14638 done_f4_14643_14667 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
