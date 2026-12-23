import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3963 : p2_3963.accept 2 ⟨⟨81920000000,102400000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3979 : p2_3979.accept 2 ⟨⟨81920000000,102400000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3963_3995 : f2_3963_3995.accept 2 ⟨⟨81920000000,102400000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3963 done_p2_3979 (by decide +kernel)
theorem done_p2_4000 : p2_4000.accept 2 ⟨⟨102400000000,122880000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4022 : p2_4022.accept 2 ⟨⟨102400000000,112640000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4041 : p2_4041.accept 2 ⟨⟨112640000000,117760000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4056 : p2_4056.accept 2 ⟨⟨117760000000,122880000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4041_4066 : f2_4041_4066.accept 2 ⟨⟨112640000000,122880000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4041 done_p2_4056 (by decide +kernel)
theorem done_f2_4022_4066 : f2_4022_4066.accept 2 ⟨⟨102400000000,122880000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4022 done_f2_4041_4066 (by decide +kernel)
theorem done_f2_4000_4066 : f2_4000_4066.accept 2 ⟨⟨102400000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4000 done_f2_4022_4066 (by decide +kernel)
theorem done_f2_3963_4066 : f2_3963_4066.accept 2 ⟨⟨81920000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3963_3995 done_f2_4000_4066 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
