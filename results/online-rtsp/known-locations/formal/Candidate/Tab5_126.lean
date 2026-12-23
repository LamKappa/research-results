import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_16146 : p5_16146.accept 5 ⟨⟨51200000000,56320000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16161 : p5_16161.accept 5 ⟨⟨51200000000,56320000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16146_16172 : f5_16146_16172.accept 5 ⟨⟨51200000000,56320000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16146 done_p5_16161 (by decide +kernel)
theorem done_p5_16177 : p5_16177.accept 5 ⟨⟨56320000000,61440000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16192 : p5_16192.accept 5 ⟨⟨56320000000,61440000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16177_16203 : f5_16177_16203.accept 5 ⟨⟨56320000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16177 done_p5_16192 (by decide +kernel)
theorem done_f5_16146_16203 : f5_16146_16203.accept 5 ⟨⟨51200000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16146_16172 done_f5_16177_16203 (by decide +kernel)
theorem done_p5_16209 : p5_16209.accept 5 ⟨⟨51200000000,56320000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16224 : p5_16224.accept 5 ⟨⟨51200000000,56320000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16209_16235 : f5_16209_16235.accept 5 ⟨⟨51200000000,56320000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16209 done_p5_16224 (by decide +kernel)
theorem done_p5_16240 : p5_16240.accept 5 ⟨⟨56320000000,61440000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16255 : p5_16255.accept 5 ⟨⟨56320000000,61440000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16240_16266 : f5_16240_16266.accept 5 ⟨⟨56320000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16240 done_p5_16255 (by decide +kernel)
theorem done_f5_16209_16266 : f5_16209_16266.accept 5 ⟨⟨51200000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16209_16235 done_f5_16240_16266 (by decide +kernel)
theorem done_f5_16146_16266 : f5_16146_16266.accept 5 ⟨⟨51200000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_16146_16203 done_f5_16209_16266 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
