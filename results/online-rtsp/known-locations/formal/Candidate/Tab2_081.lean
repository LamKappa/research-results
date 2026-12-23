import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_9163 : p2_9163.accept 2 ⟨⟨102400000000,112640000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9186 : p2_9186.accept 2 ⟨⟨102400000000,112640000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9163_9199 : f2_9163_9199.accept 2 ⟨⟨102400000000,112640000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9163 done_p2_9186 (by decide +kernel)
theorem done_p2_9204 : p2_9204.accept 2 ⟨⟨112640000000,122880000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9229 : p2_9229.accept 2 ⟨⟨112640000000,117760000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9250 : p2_9250.accept 2 ⟨⟨117760000000,122880000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9257 : p2_9257.accept 2 ⟨⟨117760000000,120320000000⟩,⟨220160000000,222720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9271 : p2_9271.accept 2 ⟨⟨117760000000,120320000000⟩,⟨222720000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9257_9281 : f2_9257_9281.accept 2 ⟨⟨117760000000,120320000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9257 done_p2_9271 (by decide +kernel)
theorem done_p2_9283 : p2_9283.accept 2 ⟨⟨120320000000,122880000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9257_9286 : f2_9257_9286.accept 2 ⟨⟨117760000000,122880000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9257_9281 done_p2_9283 (by decide +kernel)
theorem done_f2_9250_9286 : f2_9250_9286.accept 2 ⟨⟨117760000000,122880000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9250 done_f2_9257_9286 (by decide +kernel)
theorem done_f2_9229_9286 : f2_9229_9286.accept 2 ⟨⟨112640000000,122880000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9229 done_f2_9250_9286 (by decide +kernel)
theorem done_f2_9204_9286 : f2_9204_9286.accept 2 ⟨⟨112640000000,122880000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9204 done_f2_9229_9286 (by decide +kernel)
theorem done_f2_9163_9286 : f2_9163_9286.accept 2 ⟨⟨102400000000,122880000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9163_9199 done_f2_9204_9286 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
