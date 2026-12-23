import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17 : p3_17.accept 3 ⟨⟨5120000000,10240000000⟩,⟨0,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_39 : p3_39.accept 3 ⟨⟨5120000000,10240000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17_50 : f3_17_50.accept 3 ⟨⟨5120000000,10240000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17 done_p3_39 (by decide +kernel)
theorem done_p3_55 : p3_55.accept 3 ⟨⟨5120000000,10240000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_70 : p3_70.accept 3 ⟨⟨5120000000,10240000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_55_81 : f3_55_81.accept 3 ⟨⟨5120000000,10240000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_55 done_p3_70 (by decide +kernel)
theorem done_f3_17_81 : f3_17_81.accept 3 ⟨⟨5120000000,10240000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17_50 done_f3_55_81 (by decide +kernel)
theorem done_p3_87 : p3_87.accept 3 ⟨⟨5120000000,10240000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_102 : p3_102.accept 3 ⟨⟨5120000000,10240000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_87_113 : f3_87_113.accept 3 ⟨⟨5120000000,10240000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_87 done_p3_102 (by decide +kernel)
theorem done_p3_118 : p3_118.accept 3 ⟨⟨5120000000,10240000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_133 : p3_133.accept 3 ⟨⟨5120000000,10240000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_118_144 : f3_118_144.accept 3 ⟨⟨5120000000,10240000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_118 done_p3_133 (by decide +kernel)
theorem done_f3_87_144 : f3_87_144.accept 3 ⟨⟨5120000000,10240000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_87_113 done_f3_118_144 (by decide +kernel)
theorem done_f3_17_144 : f3_17_144.accept 3 ⟨⟨5120000000,10240000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17_81 done_f3_87_144 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
