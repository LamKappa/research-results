import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17171 : p5_17171.accept 5 ⟨⟨51200000000,56320000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17186 : p5_17186.accept 5 ⟨⟨51200000000,56320000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17171_17197 : f5_17171_17197.accept 5 ⟨⟨51200000000,56320000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17171 done_p5_17186 (by decide +kernel)
theorem done_p5_17202 : p5_17202.accept 5 ⟨⟨56320000000,61440000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17217 : p5_17217.accept 5 ⟨⟨56320000000,61440000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17202_17228 : f5_17202_17228.accept 5 ⟨⟨56320000000,61440000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17202 done_p5_17217 (by decide +kernel)
theorem done_f5_17171_17228 : f5_17171_17228.accept 5 ⟨⟨51200000000,61440000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17171_17197 done_f5_17202_17228 (by decide +kernel)
theorem done_p5_17234 : p5_17234.accept 5 ⟨⟨51200000000,56320000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17249 : p5_17249.accept 5 ⟨⟨51200000000,56320000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17234_17260 : f5_17234_17260.accept 5 ⟨⟨51200000000,56320000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17234 done_p5_17249 (by decide +kernel)
theorem done_p5_17265 : p5_17265.accept 5 ⟨⟨56320000000,61440000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17280 : p5_17280.accept 5 ⟨⟨56320000000,61440000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17265_17291 : f5_17265_17291.accept 5 ⟨⟨56320000000,61440000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17265 done_p5_17280 (by decide +kernel)
theorem done_f5_17234_17291 : f5_17234_17291.accept 5 ⟨⟨51200000000,61440000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17234_17260 done_f5_17265_17291 (by decide +kernel)
theorem done_f5_17171_17291 : f5_17171_17291.accept 5 ⟨⟨51200000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17171_17228 done_f5_17234_17291 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
