import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_6315 : p2_6315.accept 2 ⟨⟨87040000000,89600000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6329 : p2_6329.accept 2 ⟨⟨87040000000,89600000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6315_6340 : f2_6315_6340.accept 2 ⟨⟨87040000000,89600000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6315 done_p2_6329 (by decide +kernel)
theorem done_p2_6345 : p2_6345.accept 2 ⟨⟨89600000000,92160000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6362 : p2_6362.accept 2 ⟨⟨89600000000,90880000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6376 : p2_6376.accept 2 ⟨⟨90880000000,92160000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6362_6387 : f2_6362_6387.accept 2 ⟨⟨89600000000,92160000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6362 done_p2_6376 (by decide +kernel)
theorem done_f2_6345_6387 : f2_6345_6387.accept 2 ⟨⟨89600000000,92160000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6345 done_f2_6362_6387 (by decide +kernel)
theorem done_f2_6315_6387 : f2_6315_6387.accept 2 ⟨⟨87040000000,92160000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6315_6340 done_f2_6345_6387 (by decide +kernel)
theorem done_p2_6393 : p2_6393.accept 2 ⟨⟨87040000000,89600000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6420 : p2_6420.accept 2 ⟨⟨87040000000,89600000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6393_6431 : f2_6393_6431.accept 2 ⟨⟨87040000000,89600000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6393 done_p2_6420 (by decide +kernel)
theorem done_p2_6438 : p2_6438.accept 2 ⟨⟨89600000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6393_6456 : f2_6393_6456.accept 2 ⟨⟨87040000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6393_6431 done_p2_6438 (by decide +kernel)
theorem done_f2_6315_6456 : f2_6315_6456.accept 2 ⟨⟨87040000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6315_6387 done_f2_6393_6456 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
