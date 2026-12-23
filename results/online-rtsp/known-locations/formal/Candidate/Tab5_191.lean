import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24283 : p5_24283.accept 5 ⟨⟨112640000000,117760000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24298 : p5_24298.accept 5 ⟨⟨112640000000,117760000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24283_24309 : f5_24283_24309.accept 5 ⟨⟨112640000000,117760000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24283 done_p5_24298 (by decide +kernel)
theorem done_p5_24314 : p5_24314.accept 5 ⟨⟨117760000000,122880000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24329 : p5_24329.accept 5 ⟨⟨117760000000,122880000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24314_24340 : f5_24314_24340.accept 5 ⟨⟨117760000000,122880000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24314 done_p5_24329 (by decide +kernel)
theorem done_f5_24283_24340 : f5_24283_24340.accept 5 ⟨⟨112640000000,122880000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24283_24309 done_f5_24314_24340 (by decide +kernel)
theorem done_p5_24346 : p5_24346.accept 5 ⟨⟨112640000000,117760000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24361 : p5_24361.accept 5 ⟨⟨112640000000,117760000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24346_24372 : f5_24346_24372.accept 5 ⟨⟨112640000000,117760000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24346 done_p5_24361 (by decide +kernel)
theorem done_p5_24377 : p5_24377.accept 5 ⟨⟨117760000000,122880000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24392 : p5_24392.accept 5 ⟨⟨117760000000,122880000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24377_24403 : f5_24377_24403.accept 5 ⟨⟨117760000000,122880000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24377 done_p5_24392 (by decide +kernel)
theorem done_f5_24346_24403 : f5_24346_24403.accept 5 ⟨⟨112640000000,122880000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24346_24372 done_f5_24377_24403 (by decide +kernel)
theorem done_f5_24283_24403 : f5_24283_24403.accept 5 ⟨⟨112640000000,122880000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_24283_24340 done_f5_24346_24403 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
