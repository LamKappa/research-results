import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_13653 : p3_13653.accept 3 ⟨⟨61440000000,66560000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13668 : p3_13668.accept 3 ⟨⟨61440000000,66560000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13653_13679 : f3_13653_13679.accept 3 ⟨⟨61440000000,66560000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13653 done_p3_13668 (by decide +kernel)
theorem done_p3_13684 : p3_13684.accept 3 ⟨⟨66560000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13653_13706 : f3_13653_13706.accept 3 ⟨⟨61440000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13653_13679 done_p3_13684 (by decide +kernel)
theorem done_p3_13711 : p3_13711.accept 3 ⟨⟨61440000000,66560000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13733 : p3_13733.accept 3 ⟨⟨66560000000,71680000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13711_13739 : f3_13711_13739.accept 3 ⟨⟨61440000000,71680000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13711 done_p3_13733 (by decide +kernel)
theorem done_f3_13653_13739 : f3_13653_13739.accept 3 ⟨⟨61440000000,71680000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13653_13706 done_f3_13711_13739 (by decide +kernel)
theorem done_p3_13746 : p3_13746.accept 3 ⟨⟨71680000000,76800000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13769 : p3_13769.accept 3 ⟨⟨76800000000,81920000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13784 : p3_13784.accept 3 ⟨⟨76800000000,81920000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13769_13795 : f3_13769_13795.accept 3 ⟨⟨76800000000,81920000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13769 done_p3_13784 (by decide +kernel)
theorem done_f3_13746_13795 : f3_13746_13795.accept 3 ⟨⟨71680000000,81920000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13746 done_f3_13769_13795 (by decide +kernel)
theorem done_p3_13799 : p3_13799.accept 3 ⟨⟨71680000000,81920000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13746_13822 : f3_13746_13822.accept 3 ⟨⟨71680000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13746_13795 done_p3_13799 (by decide +kernel)
theorem done_f3_13653_13822 : f3_13653_13822.accept 3 ⟨⟨61440000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13653_13739 done_f3_13746_13822 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
