import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_4844 : p3_4844.accept 3 ⟨⟨30720000000,35840000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4867 : p3_4867.accept 3 ⟨⟨30720000000,35840000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4844_4882 : f3_4844_4882.accept 3 ⟨⟨30720000000,35840000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4844 done_p3_4867 (by decide +kernel)
theorem done_p3_4887 : p3_4887.accept 3 ⟨⟨35840000000,40960000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4908 : p3_4908.accept 3 ⟨⟨35840000000,40960000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4887_4925 : f3_4887_4925.accept 3 ⟨⟨35840000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4887 done_p3_4908 (by decide +kernel)
theorem done_f3_4844_4925 : f3_4844_4925.accept 3 ⟨⟨30720000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4844_4882 done_f3_4887_4925 (by decide +kernel)
theorem done_p3_4931 : p3_4931.accept 3 ⟨⟨30720000000,35840000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4948 : p3_4948.accept 3 ⟨⟨30720000000,35840000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4931_4959 : f3_4931_4959.accept 3 ⟨⟨30720000000,35840000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4931 done_p3_4948 (by decide +kernel)
theorem done_p3_4964 : p3_4964.accept 3 ⟨⟨35840000000,40960000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4982 : p3_4982.accept 3 ⟨⟨35840000000,40960000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4964_4994 : f3_4964_4994.accept 3 ⟨⟨35840000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4964 done_p3_4982 (by decide +kernel)
theorem done_f3_4931_4994 : f3_4931_4994.accept 3 ⟨⟨30720000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4931_4959 done_f3_4964_4994 (by decide +kernel)
theorem done_f3_4844_4994 : f3_4844_4994.accept 3 ⟨⟨30720000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_4844_4925 done_f3_4931_4994 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
