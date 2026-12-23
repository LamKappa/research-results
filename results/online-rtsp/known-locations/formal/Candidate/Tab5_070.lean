import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_8812 : p5_8812.accept 5 ⟨⟨30720000000,35840000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8827 : p5_8827.accept 5 ⟨⟨30720000000,35840000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8812_8838 : f5_8812_8838.accept 5 ⟨⟨30720000000,35840000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8812 done_p5_8827 (by decide +kernel)
theorem done_p5_8843 : p5_8843.accept 5 ⟨⟨35840000000,40960000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8858 : p5_8858.accept 5 ⟨⟨35840000000,40960000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8843_8869 : f5_8843_8869.accept 5 ⟨⟨35840000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8843 done_p5_8858 (by decide +kernel)
theorem done_f5_8812_8869 : f5_8812_8869.accept 5 ⟨⟨30720000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8812_8838 done_f5_8843_8869 (by decide +kernel)
theorem done_p5_8875 : p5_8875.accept 5 ⟨⟨30720000000,35840000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8890 : p5_8890.accept 5 ⟨⟨30720000000,35840000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8875_8901 : f5_8875_8901.accept 5 ⟨⟨30720000000,35840000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8875 done_p5_8890 (by decide +kernel)
theorem done_p5_8906 : p5_8906.accept 5 ⟨⟨35840000000,40960000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8921 : p5_8921.accept 5 ⟨⟨35840000000,40960000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8906_8932 : f5_8906_8932.accept 5 ⟨⟨35840000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8906 done_p5_8921 (by decide +kernel)
theorem done_f5_8875_8932 : f5_8875_8932.accept 5 ⟨⟨30720000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8875_8901 done_f5_8906_8932 (by decide +kernel)
theorem done_f5_8812_8932 : f5_8812_8932.accept 5 ⟨⟨30720000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_8812_8869 done_f5_8875_8932 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
