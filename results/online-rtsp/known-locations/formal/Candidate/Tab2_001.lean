import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_167 : p2_167.accept 2 ⟨⟨40960000000,51200000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_187 : p2_187.accept 2 ⟨⟨51200000000,61440000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_201 : p2_201.accept 2 ⟨⟨51200000000,61440000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_187_212 : f2_187_212.accept 2 ⟨⟨51200000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_187 done_p2_201 (by decide +kernel)
theorem done_f2_167_212 : f2_167_212.accept 2 ⟨⟨40960000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_167 done_f2_187_212 (by decide +kernel)
theorem done_p2_215 : p2_215.accept 2 ⟨⟨40960000000,51200000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_230 : p2_230.accept 2 ⟨⟨51200000000,56320000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_239 : p2_239.accept 2 ⟨⟨56320000000,58880000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_252 : p2_252.accept 2 ⟨⟨58880000000,61440000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_239_264 : f2_239_264.accept 2 ⟨⟨56320000000,61440000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_239 done_p2_252 (by decide +kernel)
theorem done_p2_270 : p2_270.accept 2 ⟨⟨56320000000,61440000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_239_281 : f2_239_281.accept 2 ⟨⟨56320000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_239_264 done_p2_270 (by decide +kernel)
theorem done_f2_230_281 : f2_230_281.accept 2 ⟨⟨51200000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_230 done_f2_239_281 (by decide +kernel)
theorem done_f2_215_281 : f2_215_281.accept 2 ⟨⟨40960000000,61440000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_215 done_f2_230_281 (by decide +kernel)
theorem done_f2_167_281 : f2_167_281.accept 2 ⟨⟨40960000000,61440000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_167_212 done_f2_215_281 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
