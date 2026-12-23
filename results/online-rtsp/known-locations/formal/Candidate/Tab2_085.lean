import Candidate.Sheet2_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_9736 : p2_9736.accept 2 ⟨⟨81920000000,92160000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9751 : p2_9751.accept 2 ⟨⟨81920000000,92160000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9736_9762 : f2_9736_9762.accept 2 ⟨⟨81920000000,92160000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9736 done_p2_9751 (by decide +kernel)
theorem done_p2_9767 : p2_9767.accept 2 ⟨⟨92160000000,102400000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9784 : p2_9784.accept 2 ⟨⟨92160000000,102400000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9767_9791 : f2_9767_9791.accept 2 ⟨⟨92160000000,102400000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9767 done_p2_9784 (by decide +kernel)
theorem done_f2_9736_9791 : f2_9736_9791.accept 2 ⟨⟨81920000000,102400000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9736_9762 done_f2_9767_9791 (by decide +kernel)
theorem done_p2_9796 : p2_9796.accept 2 ⟨⟨81920000000,92160000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9820 : p2_9820.accept 2 ⟨⟨92160000000,102400000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9796_9836 : f2_9796_9836.accept 2 ⟨⟨81920000000,102400000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9796 done_p2_9820 (by decide +kernel)
theorem done_f2_9736_9836 : f2_9736_9836.accept 2 ⟨⟨81920000000,102400000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9736_9791 done_f2_9796_9836 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
