import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_20730 : p5_20730.accept 5 ⟨⟨92160000000,97280000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20745 : p5_20745.accept 5 ⟨⟨92160000000,97280000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20730_20756 : f5_20730_20756.accept 5 ⟨⟨92160000000,97280000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20730 done_p5_20745 (by decide +kernel)
theorem done_p5_20761 : p5_20761.accept 5 ⟨⟨97280000000,102400000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20776 : p5_20776.accept 5 ⟨⟨97280000000,102400000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20761_20787 : f5_20761_20787.accept 5 ⟨⟨97280000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20761 done_p5_20776 (by decide +kernel)
theorem done_f5_20730_20787 : f5_20730_20787.accept 5 ⟨⟨92160000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20730_20756 done_f5_20761_20787 (by decide +kernel)
theorem done_p5_20793 : p5_20793.accept 5 ⟨⟨92160000000,97280000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20808 : p5_20808.accept 5 ⟨⟨92160000000,97280000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20793_20819 : f5_20793_20819.accept 5 ⟨⟨92160000000,97280000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20793 done_p5_20808 (by decide +kernel)
theorem done_p5_20824 : p5_20824.accept 5 ⟨⟨97280000000,102400000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20839 : p5_20839.accept 5 ⟨⟨97280000000,102400000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20824_20850 : f5_20824_20850.accept 5 ⟨⟨97280000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20824 done_p5_20839 (by decide +kernel)
theorem done_f5_20793_20850 : f5_20793_20850.accept 5 ⟨⟨92160000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20793_20819 done_f5_20824_20850 (by decide +kernel)
theorem done_f5_20730_20850 : f5_20730_20850.accept 5 ⟨⟨92160000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20730_20787 done_f5_20793_20850 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
