import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_9292 : p2_9292.accept 2 ⟨⟨102400000000,112640000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9319 : p2_9319.accept 2 ⟨⟨112640000000,117760000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9330 : p2_9330.accept 2 ⟨⟨117760000000,120320000000⟩,⟨225280000000,227840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9353 : p2_9353.accept 2 ⟨⟨117760000000,120320000000⟩,⟨227840000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9330_9364 : f2_9330_9364.accept 2 ⟨⟨117760000000,120320000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9330 done_p2_9353 (by decide +kernel)
theorem done_p2_9369 : p2_9369.accept 2 ⟨⟨120320000000,122880000000⟩,⟨225280000000,227840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9381 : p2_9381.accept 2 ⟨⟨120320000000,122880000000⟩,⟨227840000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9369_9395 : f2_9369_9395.accept 2 ⟨⟨120320000000,122880000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9369 done_p2_9381 (by decide +kernel)
theorem done_f2_9330_9395 : f2_9330_9395.accept 2 ⟨⟨117760000000,122880000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9330_9364 done_f2_9369_9395 (by decide +kernel)
theorem done_p2_9396 : p2_9396.accept 2 ⟨⟨117760000000,122880000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9330_9396 : f2_9330_9396.accept 2 ⟨⟨117760000000,122880000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9330_9395 done_p2_9396 (by decide +kernel)
theorem done_f2_9319_9396 : f2_9319_9396.accept 2 ⟨⟨112640000000,122880000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9319 done_f2_9330_9396 (by decide +kernel)
theorem done_p2_9400 : p2_9400.accept 2 ⟨⟨112640000000,117760000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9407 : p2_9407.accept 2 ⟨⟨117760000000,122880000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9431 : p2_9431.accept 2 ⟨⟨117760000000,122880000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9407_9431 : f2_9407_9431.accept 2 ⟨⟨117760000000,122880000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9407 done_p2_9431 (by decide +kernel)
theorem done_f2_9400_9431 : f2_9400_9431.accept 2 ⟨⟨112640000000,122880000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9400 done_f2_9407_9431 (by decide +kernel)
theorem done_f2_9319_9431 : f2_9319_9431.accept 2 ⟨⟨112640000000,122880000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9319_9396 done_f2_9400_9431 (by decide +kernel)
theorem done_f2_9292_9431 : f2_9292_9431.accept 2 ⟨⟨102400000000,122880000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9292 done_f2_9319_9431 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
