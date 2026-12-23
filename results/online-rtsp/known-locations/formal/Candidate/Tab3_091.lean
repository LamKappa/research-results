import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_11664 : p3_11664.accept 3 ⟨⟨51200000000,56320000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11683 : p3_11683.accept 3 ⟨⟨51200000000,56320000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11664_11700 : f3_11664_11700.accept 3 ⟨⟨51200000000,56320000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11664 done_p3_11683 (by decide +kernel)
theorem done_p3_11705 : p3_11705.accept 3 ⟨⟨56320000000,61440000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11723 : p3_11723.accept 3 ⟨⟨56320000000,61440000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11705_11743 : f3_11705_11743.accept 3 ⟨⟨56320000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11705 done_p3_11723 (by decide +kernel)
theorem done_f3_11664_11743 : f3_11664_11743.accept 3 ⟨⟨51200000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11664_11700 done_f3_11705_11743 (by decide +kernel)
theorem done_p3_11750 : p3_11750.accept 3 ⟨⟨51200000000,56320000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11771 : p3_11771.accept 3 ⟨⟨51200000000,56320000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11750_11793 : f3_11750_11793.accept 3 ⟨⟨51200000000,56320000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11750 done_p3_11771 (by decide +kernel)
theorem done_p3_11799 : p3_11799.accept 3 ⟨⟨56320000000,61440000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11821 : p3_11821.accept 3 ⟨⟨56320000000,61440000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11799_11836 : f3_11799_11836.accept 3 ⟨⟨56320000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11799 done_p3_11821 (by decide +kernel)
theorem done_f3_11750_11836 : f3_11750_11836.accept 3 ⟨⟨51200000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11750_11793 done_f3_11799_11836 (by decide +kernel)
theorem done_f3_11664_11836 : f3_11664_11836.accept 3 ⟨⟨51200000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11664_11743 done_f3_11750_11836 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
