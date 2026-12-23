import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_6014 : p4_6014.accept 4 ⟨⟨51200000000,56320000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6039 : p4_6039.accept 4 ⟨⟨51200000000,53760000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6055 : p4_6055.accept 4 ⟨⟨53760000000,56320000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6039_6065 : f4_6039_6065.accept 4 ⟨⟨51200000000,56320000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6039 done_p4_6055 (by decide +kernel)
theorem done_f4_6014_6065 : f4_6014_6065.accept 4 ⟨⟨51200000000,56320000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6014 done_f4_6039_6065 (by decide +kernel)
theorem done_p4_6070 : p4_6070.accept 4 ⟨⟨56320000000,61440000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6095 : p4_6095.accept 4 ⟨⟨56320000000,61440000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6070_6110 : f4_6070_6110.accept 4 ⟨⟨56320000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6070 done_p4_6095 (by decide +kernel)
theorem done_f4_6014_6110 : f4_6014_6110.accept 4 ⟨⟨51200000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6014_6065 done_f4_6070_6110 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
