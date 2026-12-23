import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_11570 : p3_11570.accept 3 ⟨⟨40960000000,46080000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11588 : p3_11588.accept 3 ⟨⟨40960000000,46080000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11570_11602 : f3_11570_11602.accept 3 ⟨⟨40960000000,46080000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11570 done_p3_11588 (by decide +kernel)
theorem done_p3_11607 : p3_11607.accept 3 ⟨⟨46080000000,48640000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11615 : p3_11615.accept 3 ⟨⟨48640000000,51200000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11607_11632 : f3_11607_11632.accept 3 ⟨⟨46080000000,51200000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11607 done_p3_11615 (by decide +kernel)
theorem done_p3_11636 : p3_11636.accept 3 ⟨⟨46080000000,51200000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11607_11657 : f3_11607_11657.accept 3 ⟨⟨46080000000,51200000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11607_11632 done_p3_11636 (by decide +kernel)
theorem done_f3_11570_11657 : f3_11570_11657.accept 3 ⟨⟨40960000000,51200000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11570_11602 done_f3_11607_11657 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
