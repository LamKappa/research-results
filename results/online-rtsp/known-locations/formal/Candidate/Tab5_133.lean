import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17044 : p5_17044.accept 5 ⟨⟨40960000000,46080000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17059 : p5_17059.accept 5 ⟨⟨40960000000,46080000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17044_17070 : f5_17044_17070.accept 5 ⟨⟨40960000000,46080000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17044 done_p5_17059 (by decide +kernel)
theorem done_p5_17075 : p5_17075.accept 5 ⟨⟨46080000000,51200000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17090 : p5_17090.accept 5 ⟨⟨46080000000,51200000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17075_17101 : f5_17075_17101.accept 5 ⟨⟨46080000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17075 done_p5_17090 (by decide +kernel)
theorem done_f5_17044_17101 : f5_17044_17101.accept 5 ⟨⟨40960000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17044_17070 done_f5_17075_17101 (by decide +kernel)
theorem done_p5_17107 : p5_17107.accept 5 ⟨⟨40960000000,46080000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17122 : p5_17122.accept 5 ⟨⟨40960000000,46080000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17107_17133 : f5_17107_17133.accept 5 ⟨⟨40960000000,46080000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17107 done_p5_17122 (by decide +kernel)
theorem done_p5_17138 : p5_17138.accept 5 ⟨⟨46080000000,51200000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17153 : p5_17153.accept 5 ⟨⟨46080000000,51200000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17138_17164 : f5_17138_17164.accept 5 ⟨⟨46080000000,51200000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17138 done_p5_17153 (by decide +kernel)
theorem done_f5_17107_17164 : f5_17107_17164.accept 5 ⟨⟨40960000000,51200000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17107_17133 done_f5_17138_17164 (by decide +kernel)
theorem done_f5_17044_17164 : f5_17044_17164.accept 5 ⟨⟨40960000000,51200000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17044_17101 done_f5_17107_17164 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
