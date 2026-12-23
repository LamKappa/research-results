import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_16019 : p5_16019.accept 5 ⟨⟨40960000000,46080000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16034 : p5_16034.accept 5 ⟨⟨40960000000,46080000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16019_16045 : f5_16019_16045.accept 5 ⟨⟨40960000000,46080000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16019 done_p5_16034 (by decide +kernel)
theorem done_p5_16050 : p5_16050.accept 5 ⟨⟨46080000000,51200000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16065 : p5_16065.accept 5 ⟨⟨46080000000,51200000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16050_16076 : f5_16050_16076.accept 5 ⟨⟨46080000000,51200000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16050 done_p5_16065 (by decide +kernel)
theorem done_f5_16019_16076 : f5_16019_16076.accept 5 ⟨⟨40960000000,51200000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16019_16045 done_f5_16050_16076 (by decide +kernel)
theorem done_p5_16082 : p5_16082.accept 5 ⟨⟨40960000000,46080000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16097 : p5_16097.accept 5 ⟨⟨40960000000,46080000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16082_16108 : f5_16082_16108.accept 5 ⟨⟨40960000000,46080000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16082 done_p5_16097 (by decide +kernel)
theorem done_p5_16113 : p5_16113.accept 5 ⟨⟨46080000000,51200000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16128 : p5_16128.accept 5 ⟨⟨46080000000,51200000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16113_16139 : f5_16113_16139.accept 5 ⟨⟨46080000000,51200000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16113 done_p5_16128 (by decide +kernel)
theorem done_f5_16082_16139 : f5_16082_16139.accept 5 ⟨⟨40960000000,51200000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16082_16108 done_f5_16113_16139 (by decide +kernel)
theorem done_f5_16019_16139 : f5_16019_16139.accept 5 ⟨⟨40960000000,51200000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_16019_16076 done_f5_16082_16139 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
