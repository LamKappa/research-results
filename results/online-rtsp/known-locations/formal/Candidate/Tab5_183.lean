import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_23260 : p5_23260.accept 5 ⟨⟨112640000000,117760000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23275 : p5_23275.accept 5 ⟨⟨112640000000,117760000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23260_23286 : f5_23260_23286.accept 5 ⟨⟨112640000000,117760000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23260 done_p5_23275 (by decide +kernel)
theorem done_p5_23291 : p5_23291.accept 5 ⟨⟨117760000000,122880000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23306 : p5_23306.accept 5 ⟨⟨117760000000,122880000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23291_23317 : f5_23291_23317.accept 5 ⟨⟨117760000000,122880000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23291 done_p5_23306 (by decide +kernel)
theorem done_f5_23260_23317 : f5_23260_23317.accept 5 ⟨⟨112640000000,122880000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23260_23286 done_f5_23291_23317 (by decide +kernel)
theorem done_p5_23323 : p5_23323.accept 5 ⟨⟨112640000000,117760000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23338 : p5_23338.accept 5 ⟨⟨112640000000,117760000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23323_23349 : f5_23323_23349.accept 5 ⟨⟨112640000000,117760000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23323 done_p5_23338 (by decide +kernel)
theorem done_p5_23354 : p5_23354.accept 5 ⟨⟨117760000000,122880000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23369 : p5_23369.accept 5 ⟨⟨117760000000,122880000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23354_23380 : f5_23354_23380.accept 5 ⟨⟨117760000000,122880000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23354 done_p5_23369 (by decide +kernel)
theorem done_f5_23323_23380 : f5_23323_23380.accept 5 ⟨⟨112640000000,122880000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23323_23349 done_f5_23354_23380 (by decide +kernel)
theorem done_f5_23260_23380 : f5_23260_23380.accept 5 ⟨⟨112640000000,122880000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_23260_23317 done_f5_23323_23380 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
