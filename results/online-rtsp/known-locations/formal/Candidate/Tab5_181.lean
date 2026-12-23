import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_22969 : p5_22969.accept 5 ⟨⟨112640000000,117760000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22984 : p5_22984.accept 5 ⟨⟨112640000000,117760000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22969_22995 : f5_22969_22995.accept 5 ⟨⟨112640000000,117760000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22969 done_p5_22984 (by decide +kernel)
theorem done_p5_23000 : p5_23000.accept 5 ⟨⟨117760000000,122880000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22969_23014 : f5_22969_23014.accept 5 ⟨⟨112640000000,122880000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22969_22995 done_p5_23000 (by decide +kernel)
theorem done_p5_23020 : p5_23020.accept 5 ⟨⟨112640000000,117760000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23035 : p5_23035.accept 5 ⟨⟨112640000000,117760000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23020_23046 : f5_23020_23046.accept 5 ⟨⟨112640000000,117760000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23020 done_p5_23035 (by decide +kernel)
theorem done_p5_23051 : p5_23051.accept 5 ⟨⟨117760000000,122880000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23066 : p5_23066.accept 5 ⟨⟨117760000000,122880000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23051_23077 : f5_23051_23077.accept 5 ⟨⟨117760000000,122880000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23051 done_p5_23066 (by decide +kernel)
theorem done_f5_23020_23077 : f5_23020_23077.accept 5 ⟨⟨112640000000,122880000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23020_23046 done_f5_23051_23077 (by decide +kernel)
theorem done_f5_22969_23077 : f5_22969_23077.accept 5 ⟨⟨112640000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_22969_23014 done_f5_23020_23077 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
