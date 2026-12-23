import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_22651 : p5_22651.accept 5 ⟨⟨92160000000,97280000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22666 : p5_22666.accept 5 ⟨⟨92160000000,97280000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22651_22677 : f5_22651_22677.accept 5 ⟨⟨92160000000,97280000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22651 done_p5_22666 (by decide +kernel)
theorem done_p5_22682 : p5_22682.accept 5 ⟨⟨97280000000,102400000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22697 : p5_22697.accept 5 ⟨⟨97280000000,102400000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22682_22708 : f5_22682_22708.accept 5 ⟨⟨97280000000,102400000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22682 done_p5_22697 (by decide +kernel)
theorem done_f5_22651_22708 : f5_22651_22708.accept 5 ⟨⟨92160000000,102400000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22651_22677 done_f5_22682_22708 (by decide +kernel)
theorem done_p5_22714 : p5_22714.accept 5 ⟨⟨92160000000,97280000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22729 : p5_22729.accept 5 ⟨⟨92160000000,97280000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22714_22740 : f5_22714_22740.accept 5 ⟨⟨92160000000,97280000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22714 done_p5_22729 (by decide +kernel)
theorem done_p5_22745 : p5_22745.accept 5 ⟨⟨97280000000,102400000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22760 : p5_22760.accept 5 ⟨⟨97280000000,102400000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22745_22771 : f5_22745_22771.accept 5 ⟨⟨97280000000,102400000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22745 done_p5_22760 (by decide +kernel)
theorem done_f5_22714_22771 : f5_22714_22771.accept 5 ⟨⟨92160000000,102400000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22714_22740 done_f5_22745_22771 (by decide +kernel)
theorem done_f5_22651_22771 : f5_22651_22771.accept 5 ⟨⟨92160000000,102400000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_22651_22708 done_f5_22714_22771 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
