import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8232 : p4_8232.accept 4 ⟨⟨40960000000,46080000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8245 : p4_8245.accept 4 ⟨⟨40960000000,46080000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8232_8256 : f4_8232_8256.accept 4 ⟨⟨40960000000,46080000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8232 done_p4_8245 (by decide +kernel)
theorem done_p4_8261 : p4_8261.accept 4 ⟨⟨46080000000,51200000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8276 : p4_8276.accept 4 ⟨⟨46080000000,51200000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8261_8287 : f4_8261_8287.accept 4 ⟨⟨46080000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8261 done_p4_8276 (by decide +kernel)
theorem done_f4_8232_8287 : f4_8232_8287.accept 4 ⟨⟨40960000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8232_8256 done_f4_8261_8287 (by decide +kernel)
theorem done_p4_8293 : p4_8293.accept 4 ⟨⟨40960000000,46080000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8308 : p4_8308.accept 4 ⟨⟨40960000000,46080000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8293_8319 : f4_8293_8319.accept 4 ⟨⟨40960000000,46080000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8293 done_p4_8308 (by decide +kernel)
theorem done_p4_8324 : p4_8324.accept 4 ⟨⟨46080000000,51200000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8339 : p4_8339.accept 4 ⟨⟨46080000000,51200000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8324_8354 : f4_8324_8354.accept 4 ⟨⟨46080000000,51200000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8324 done_p4_8339 (by decide +kernel)
theorem done_f4_8293_8354 : f4_8293_8354.accept 4 ⟨⟨40960000000,51200000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8293_8319 done_f4_8324_8354 (by decide +kernel)
theorem done_f4_8232_8354 : f4_8232_8354.accept 4 ⟨⟨40960000000,51200000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8232_8287 done_f4_8293_8354 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
