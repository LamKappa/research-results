import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_12696 : p3_12696.accept 3 ⟨⟨71680000000,76800000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12722 : p3_12722.accept 3 ⟨⟨71680000000,76800000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12696_12733 : f3_12696_12733.accept 3 ⟨⟨71680000000,76800000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12696 done_p3_12722 (by decide +kernel)
theorem done_p3_12739 : p3_12739.accept 3 ⟨⟨76800000000,79360000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12760 : p3_12760.accept 3 ⟨⟨79360000000,81920000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12739_12765 : f3_12739_12765.accept 3 ⟨⟨76800000000,81920000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12739 done_p3_12760 (by decide +kernel)
theorem done_p3_12770 : p3_12770.accept 3 ⟨⟨76800000000,81920000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12739_12786 : f3_12739_12786.accept 3 ⟨⟨76800000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12739_12765 done_p3_12770 (by decide +kernel)
theorem done_f3_12696_12786 : f3_12696_12786.accept 3 ⟨⟨71680000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12696_12733 done_f3_12739_12786 (by decide +kernel)
theorem done_p3_12792 : p3_12792.accept 3 ⟨⟨71680000000,76800000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12807 : p3_12807.accept 3 ⟨⟨71680000000,76800000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12792_12818 : f3_12792_12818.accept 3 ⟨⟨71680000000,76800000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12792 done_p3_12807 (by decide +kernel)
theorem done_p3_12823 : p3_12823.accept 3 ⟨⟨76800000000,81920000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12844 : p3_12844.accept 3 ⟨⟨76800000000,81920000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12823_12857 : f3_12823_12857.accept 3 ⟨⟨76800000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12823 done_p3_12844 (by decide +kernel)
theorem done_f3_12792_12857 : f3_12792_12857.accept 3 ⟨⟨71680000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12792_12818 done_f3_12823_12857 (by decide +kernel)
theorem done_f3_12696_12857 : f3_12696_12857.accept 3 ⟨⟨71680000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12696_12786 done_f3_12792_12857 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
