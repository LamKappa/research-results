import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5 : p2_5.accept 2 ⟨⟨0,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_17 : p2_17.accept 2 ⟨⟨20480000000,40960000000⟩,⟨0,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_41 : p2_41.accept 2 ⟨⟨20480000000,40960000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_17_57 : f2_17_57.accept 2 ⟨⟨20480000000,40960000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_17 done_p2_41 (by decide +kernel)
theorem done_p2_61 : p2_61.accept 2 ⟨⟨20480000000,40960000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_80 : p2_80.accept 2 ⟨⟨20480000000,40960000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_61_92 : f2_61_92.accept 2 ⟨⟨20480000000,40960000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_61 done_p2_80 (by decide +kernel)
theorem done_f2_17_92 : f2_17_92.accept 2 ⟨⟨20480000000,40960000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_17_57 done_f2_61_92 (by decide +kernel)
theorem done_p2_98 : p2_98.accept 2 ⟨⟨20480000000,40960000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_114 : p2_114.accept 2 ⟨⟨20480000000,40960000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_98_126 : f2_98_126.accept 2 ⟨⟨20480000000,40960000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_98 done_p2_114 (by decide +kernel)
theorem done_p2_131 : p2_131.accept 2 ⟨⟨20480000000,40960000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_146 : p2_146.accept 2 ⟨⟨20480000000,40960000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_131_157 : f2_131_157.accept 2 ⟨⟨20480000000,40960000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_131 done_p2_146 (by decide +kernel)
theorem done_f2_98_157 : f2_98_157.accept 2 ⟨⟨20480000000,40960000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_98_126 done_f2_131_157 (by decide +kernel)
theorem done_f2_17_157 : f2_17_157.accept 2 ⟨⟨20480000000,40960000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_17_92 done_f2_98_157 (by decide +kernel)
theorem done_f2_5_157 : f2_5_157.accept 2 ⟨⟨0,40960000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5 done_f2_17_157 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
