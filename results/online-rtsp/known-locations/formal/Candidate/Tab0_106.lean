import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_11013 : p0_11013.accept 0 ⟨⟨122880000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11032 : p0_11032.accept 0 ⟨⟨122880000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11013_11043 : f0_11013_11043.accept 0 ⟨⟨122880000000,143360000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_11013 done_p0_11032 (by decide +kernel)
theorem done_p0_11051 : p0_11051.accept 0 ⟨⟨143360000000,153600000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11074 : p0_11074.accept 0 ⟨⟨143360000000,153600000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11051_11086 : f0_11051_11086.accept 0 ⟨⟨143360000000,153600000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_11051 done_p0_11074 (by decide +kernel)
theorem done_p0_11090 : p0_11090.accept 0 ⟨⟨153600000000,163840000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11051_11111 : f0_11051_11111.accept 0 ⟨⟨143360000000,163840000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_11051_11086 done_p0_11090 (by decide +kernel)
theorem done_p0_11115 : p0_11115.accept 0 ⟨⟨143360000000,153600000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11128 : p0_11128.accept 0 ⟨⟨153600000000,163840000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_11149 : p0_11149.accept 0 ⟨⟨153600000000,163840000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_11128_11172 : f0_11128_11172.accept 0 ⟨⟨153600000000,163840000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_11128 done_p0_11149 (by decide +kernel)
theorem done_f0_11115_11172 : f0_11115_11172.accept 0 ⟨⟨143360000000,163840000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_11115 done_f0_11128_11172 (by decide +kernel)
theorem done_f0_11051_11172 : f0_11051_11172.accept 0 ⟨⟨143360000000,163840000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_11051_11111 done_f0_11115_11172 (by decide +kernel)
theorem done_f0_11013_11172 : f0_11013_11172.accept 0 ⟨⟨122880000000,163840000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_11013_11043 done_f0_11051_11172 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
