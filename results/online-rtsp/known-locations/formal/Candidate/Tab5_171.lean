import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_21720 : p5_21720.accept 5 ⟨⟨92160000000,97280000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21735 : p5_21735.accept 5 ⟨⟨92160000000,97280000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21720_21746 : f5_21720_21746.accept 5 ⟨⟨92160000000,97280000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21720 done_p5_21735 (by decide +kernel)
theorem done_p5_21751 : p5_21751.accept 5 ⟨⟨97280000000,102400000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21766 : p5_21766.accept 5 ⟨⟨97280000000,102400000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21751_21777 : f5_21751_21777.accept 5 ⟨⟨97280000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21751 done_p5_21766 (by decide +kernel)
theorem done_f5_21720_21777 : f5_21720_21777.accept 5 ⟨⟨92160000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21720_21746 done_f5_21751_21777 (by decide +kernel)
theorem done_p5_21783 : p5_21783.accept 5 ⟨⟨92160000000,97280000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21798 : p5_21798.accept 5 ⟨⟨92160000000,97280000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21783_21809 : f5_21783_21809.accept 5 ⟨⟨92160000000,97280000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21783 done_p5_21798 (by decide +kernel)
theorem done_p5_21814 : p5_21814.accept 5 ⟨⟨97280000000,102400000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21829 : p5_21829.accept 5 ⟨⟨97280000000,102400000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21814_21840 : f5_21814_21840.accept 5 ⟨⟨97280000000,102400000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21814 done_p5_21829 (by decide +kernel)
theorem done_f5_21783_21840 : f5_21783_21840.accept 5 ⟨⟨92160000000,102400000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21783_21809 done_f5_21814_21840 (by decide +kernel)
theorem done_f5_21720_21840 : f5_21720_21840.accept 5 ⟨⟨92160000000,102400000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_21720_21777 done_f5_21783_21840 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
