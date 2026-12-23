import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_5 : p4_5.accept 4 ⟨⟨0,10240000000⟩,⟨0,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13 : p4_13.accept 4 ⟨⟨10240000000,20480000000⟩,⟨0,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_35 : p4_35.accept 4 ⟨⟨10240000000,20480000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13_46 : f4_13_46.accept 4 ⟨⟨10240000000,20480000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_13 done_p4_35 (by decide +kernel)
theorem done_p4_51 : p4_51.accept 4 ⟨⟨10240000000,20480000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_66 : p4_66.accept 4 ⟨⟨10240000000,20480000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_51_77 : f4_51_77.accept 4 ⟨⟨10240000000,20480000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_51 done_p4_66 (by decide +kernel)
theorem done_f4_13_77 : f4_13_77.accept 4 ⟨⟨10240000000,20480000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13_46 done_f4_51_77 (by decide +kernel)
theorem done_p4_84 : p4_84.accept 4 ⟨⟨10240000000,20480000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_100 : p4_100.accept 4 ⟨⟨10240000000,20480000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_84_114 : f4_84_114.accept 4 ⟨⟨10240000000,20480000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_84 done_p4_100 (by decide +kernel)
theorem done_p4_120 : p4_120.accept 4 ⟨⟨10240000000,20480000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_139 : p4_139.accept 4 ⟨⟨10240000000,20480000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_120_145 : f4_120_145.accept 4 ⟨⟨10240000000,20480000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_120 done_p4_139 (by decide +kernel)
theorem done_f4_84_145 : f4_84_145.accept 4 ⟨⟨10240000000,20480000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_84_114 done_f4_120_145 (by decide +kernel)
theorem done_p4_150 : p4_150.accept 4 ⟨⟨10240000000,20480000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_165 : p4_165.accept 4 ⟨⟨10240000000,20480000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_150_184 : f4_150_184.accept 4 ⟨⟨10240000000,20480000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_150 done_p4_165 (by decide +kernel)
theorem done_f4_84_184 : f4_84_184.accept 4 ⟨⟨10240000000,20480000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_84_145 done_f4_150_184 (by decide +kernel)
theorem done_f4_13_184 : f4_13_184.accept 4 ⟨⟨10240000000,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13_77 done_f4_84_184 (by decide +kernel)
theorem done_f4_5_184 : f4_5_184.accept 4 ⟨⟨0,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5 done_f4_13_184 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
