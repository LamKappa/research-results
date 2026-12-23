import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_17 : p1_17.accept 1 ⟨⟨5120000000,10240000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_36 : p1_36.accept 1 ⟨⟨5120000000,10240000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_17_52 : f1_17_52.accept 1 ⟨⟨5120000000,10240000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_17 done_p1_36 (by decide +kernel)
theorem done_p1_55 : p1_55.accept 1 ⟨⟨5120000000,10240000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_17_71 : f1_17_71.accept 1 ⟨⟨5120000000,10240000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_17_52 done_p1_55 (by decide +kernel)
theorem done_p1_75 : p1_75.accept 1 ⟨⟨5120000000,10240000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_94 : p1_94.accept 1 ⟨⟨5120000000,10240000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_75_110 : f1_75_110.accept 1 ⟨⟨5120000000,10240000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_75 done_p1_94 (by decide +kernel)
theorem done_f1_17_110 : f1_17_110.accept 1 ⟨⟨5120000000,10240000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_17_71 done_f1_75_110 (by decide +kernel)
theorem done_p1_115 : p1_115.accept 1 ⟨⟨5120000000,10240000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_134 : p1_134.accept 1 ⟨⟨5120000000,10240000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_115_150 : f1_115_150.accept 1 ⟨⟨5120000000,10240000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_115 done_p1_134 (by decide +kernel)
theorem done_p1_154 : p1_154.accept 1 ⟨⟨5120000000,10240000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_173 : p1_173.accept 1 ⟨⟨5120000000,10240000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_154_189 : f1_154_189.accept 1 ⟨⟨5120000000,10240000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_154 done_p1_173 (by decide +kernel)
theorem done_f1_115_189 : f1_115_189.accept 1 ⟨⟨5120000000,10240000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_115_150 done_f1_154_189 (by decide +kernel)
theorem done_f1_17_189 : f1_17_189.accept 1 ⟨⟨5120000000,10240000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_17_110 done_f1_115_189 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
