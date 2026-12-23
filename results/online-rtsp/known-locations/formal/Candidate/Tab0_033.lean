import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4205 : p0_4205.accept 0 ⟨⟨20480000000,30720000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4220 : p0_4220.accept 0 ⟨⟨20480000000,30720000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4205_4231 : f0_4205_4231.accept 0 ⟨⟨20480000000,30720000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4205 done_p0_4220 (by decide +kernel)
theorem done_p0_4236 : p0_4236.accept 0 ⟨⟨30720000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4251 : p0_4251.accept 0 ⟨⟨30720000000,40960000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4236_4262 : f0_4236_4262.accept 0 ⟨⟨30720000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4236 done_p0_4251 (by decide +kernel)
theorem done_f0_4205_4262 : f0_4205_4262.accept 0 ⟨⟨20480000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4205_4231 done_f0_4236_4262 (by decide +kernel)
theorem done_p0_4268 : p0_4268.accept 0 ⟨⟨20480000000,30720000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4283 : p0_4283.accept 0 ⟨⟨20480000000,30720000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4268_4294 : f0_4268_4294.accept 0 ⟨⟨20480000000,30720000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4268 done_p0_4283 (by decide +kernel)
theorem done_p0_4299 : p0_4299.accept 0 ⟨⟨30720000000,40960000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4314 : p0_4314.accept 0 ⟨⟨30720000000,40960000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4299_4325 : f0_4299_4325.accept 0 ⟨⟨30720000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4299 done_p0_4314 (by decide +kernel)
theorem done_f0_4268_4325 : f0_4268_4325.accept 0 ⟨⟨20480000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4268_4294 done_f0_4299_4325 (by decide +kernel)
theorem done_f0_4205_4325 : f0_4205_4325.accept 0 ⟨⟨20480000000,40960000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4205_4262 done_f0_4268_4325 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
