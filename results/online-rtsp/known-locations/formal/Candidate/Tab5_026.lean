import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_3325 : p5_3325.accept 5 ⟨⟨10240000000,15360000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3340 : p5_3340.accept 5 ⟨⟨10240000000,15360000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3325_3351 : f5_3325_3351.accept 5 ⟨⟨10240000000,15360000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3325 done_p5_3340 (by decide +kernel)
theorem done_p5_3357 : p5_3357.accept 5 ⟨⟨15360000000,17920000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3372 : p5_3372.accept 5 ⟨⟨17920000000,20480000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3357_3381 : f5_3357_3381.accept 5 ⟨⟨15360000000,20480000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_3357 done_p5_3372 (by decide +kernel)
theorem done_p5_3386 : p5_3386.accept 5 ⟨⟨15360000000,20480000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3357_3406 : f5_3357_3406.accept 5 ⟨⟨15360000000,20480000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_3357_3381 done_p5_3386 (by decide +kernel)
theorem done_f5_3325_3406 : f5_3325_3406.accept 5 ⟨⟨10240000000,20480000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3325_3351 done_f5_3357_3406 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
