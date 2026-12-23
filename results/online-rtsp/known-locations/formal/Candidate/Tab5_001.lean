import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17 : p5_17.accept 5 ⟨⟨5120000000,10240000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_36 : p5_36.accept 5 ⟨⟨5120000000,10240000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17_52 : f5_17_52.accept 5 ⟨⟨5120000000,10240000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17 done_p5_36 (by decide +kernel)
theorem done_p5_55 : p5_55.accept 5 ⟨⟨5120000000,10240000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17_71 : f5_17_71.accept 5 ⟨⟨5120000000,10240000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17_52 done_p5_55 (by decide +kernel)
theorem done_p5_75 : p5_75.accept 5 ⟨⟨5120000000,10240000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_94 : p5_94.accept 5 ⟨⟨5120000000,10240000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_75_110 : f5_75_110.accept 5 ⟨⟨5120000000,10240000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_75 done_p5_94 (by decide +kernel)
theorem done_f5_17_110 : f5_17_110.accept 5 ⟨⟨5120000000,10240000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17_71 done_f5_75_110 (by decide +kernel)
theorem done_p5_115 : p5_115.accept 5 ⟨⟨5120000000,10240000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_134 : p5_134.accept 5 ⟨⟨5120000000,10240000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_115_150 : f5_115_150.accept 5 ⟨⟨5120000000,10240000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_115 done_p5_134 (by decide +kernel)
theorem done_p5_154 : p5_154.accept 5 ⟨⟨5120000000,10240000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_173 : p5_173.accept 5 ⟨⟨5120000000,10240000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_154_189 : f5_154_189.accept 5 ⟨⟨5120000000,10240000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_154 done_p5_173 (by decide +kernel)
theorem done_f5_115_189 : f5_115_189.accept 5 ⟨⟨5120000000,10240000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_115_150 done_f5_154_189 (by decide +kernel)
theorem done_f5_17_189 : f5_17_189.accept 5 ⟨⟨5120000000,10240000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17_110 done_f5_115_189 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
