import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_16460 : p3_16460.accept 3 ⟨⟨81920000000,84480000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16481 : p3_16481.accept 3 ⟨⟨84480000000,87040000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16460_16492 : f3_16460_16492.accept 3 ⟨⟨81920000000,87040000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16460 done_p3_16481 (by decide +kernel)
theorem done_p3_16499 : p3_16499.accept 3 ⟨⟨81920000000,83200000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16514 : p3_16514.accept 3 ⟨⟨83200000000,84480000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16499_16525 : f3_16499_16525.accept 3 ⟨⟨81920000000,84480000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16499 done_p3_16514 (by decide +kernel)
theorem done_p3_16530 : p3_16530.accept 3 ⟨⟨81920000000,84480000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16499_16542 : f3_16499_16542.accept 3 ⟨⟨81920000000,84480000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16499_16525 done_p3_16530 (by decide +kernel)
theorem done_p3_16547 : p3_16547.accept 3 ⟨⟨84480000000,87040000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16562 : p3_16562.accept 3 ⟨⟨84480000000,87040000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16547_16571 : f3_16547_16571.accept 3 ⟨⟨84480000000,87040000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16547 done_p3_16562 (by decide +kernel)
theorem done_f3_16499_16571 : f3_16499_16571.accept 3 ⟨⟨81920000000,87040000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16499_16542 done_f3_16547_16571 (by decide +kernel)
theorem done_f3_16460_16571 : f3_16460_16571.accept 3 ⟨⟨81920000000,87040000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16460_16492 done_f3_16499_16571 (by decide +kernel)
theorem done_p3_16576 : p3_16576.accept 3 ⟨⟨87040000000,92160000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16597 : p3_16597.accept 3 ⟨⟨87040000000,89600000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16615 : p3_16615.accept 3 ⟨⟨89600000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16597_16624 : f3_16597_16624.accept 3 ⟨⟨87040000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16597 done_p3_16615 (by decide +kernel)
theorem done_f3_16576_16624 : f3_16576_16624.accept 3 ⟨⟨87040000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16576 done_f3_16597_16624 (by decide +kernel)
theorem done_f3_16460_16624 : f3_16460_16624.accept 3 ⟨⟨81920000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16460_16571 done_f3_16576_16624 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
