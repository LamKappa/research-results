import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_4717 : p3_4717.accept 3 ⟨⟨20480000000,25600000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4732 : p3_4732.accept 3 ⟨⟨20480000000,25600000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4717_4743 : f3_4717_4743.accept 3 ⟨⟨20480000000,25600000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4717 done_p3_4732 (by decide +kernel)
theorem done_p3_4748 : p3_4748.accept 3 ⟨⟨25600000000,30720000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4763 : p3_4763.accept 3 ⟨⟨25600000000,30720000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4748_4774 : f3_4748_4774.accept 3 ⟨⟨25600000000,30720000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4748 done_p3_4763 (by decide +kernel)
theorem done_f3_4717_4774 : f3_4717_4774.accept 3 ⟨⟨20480000000,30720000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4717_4743 done_f3_4748_4774 (by decide +kernel)
theorem done_p3_4780 : p3_4780.accept 3 ⟨⟨20480000000,25600000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4795 : p3_4795.accept 3 ⟨⟨20480000000,25600000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4780_4806 : f3_4780_4806.accept 3 ⟨⟨20480000000,25600000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4780 done_p3_4795 (by decide +kernel)
theorem done_p3_4811 : p3_4811.accept 3 ⟨⟨25600000000,30720000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4826 : p3_4826.accept 3 ⟨⟨25600000000,30720000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4811_4837 : f3_4811_4837.accept 3 ⟨⟨25600000000,30720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4811 done_p3_4826 (by decide +kernel)
theorem done_f3_4780_4837 : f3_4780_4837.accept 3 ⟨⟨20480000000,30720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4780_4806 done_f3_4811_4837 (by decide +kernel)
theorem done_f3_4717_4837 : f3_4717_4837.accept 3 ⟨⟨20480000000,30720000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_4717_4774 done_f3_4780_4837 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
