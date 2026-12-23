import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_10448 : p3_10448.accept 3 ⟨⟨61440000000,64000000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10461 : p3_10461.accept 3 ⟨⟨61440000000,64000000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10448_10472 : f3_10448_10472.accept 3 ⟨⟨61440000000,64000000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10448 done_p3_10461 (by decide +kernel)
theorem done_p3_10476 : p3_10476.accept 3 ⟨⟨64000000000,66560000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10448_10489 : f3_10448_10489.accept 3 ⟨⟨61440000000,66560000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10448_10472 done_p3_10476 (by decide +kernel)
theorem done_p3_10493 : p3_10493.accept 3 ⟨⟨61440000000,64000000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10502 : p3_10502.accept 3 ⟨⟨64000000000,66560000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10517 : p3_10517.accept 3 ⟨⟨64000000000,66560000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10502_10528 : f3_10502_10528.accept 3 ⟨⟨64000000000,66560000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10502 done_p3_10517 (by decide +kernel)
theorem done_f3_10493_10528 : f3_10493_10528.accept 3 ⟨⟨61440000000,66560000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10493 done_f3_10502_10528 (by decide +kernel)
theorem done_f3_10448_10528 : f3_10448_10528.accept 3 ⟨⟨61440000000,66560000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10448_10489 done_f3_10493_10528 (by decide +kernel)
theorem done_p3_10534 : p3_10534.accept 3 ⟨⟨66560000000,69120000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10549 : p3_10549.accept 3 ⟨⟨69120000000,71680000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10534_10560 : f3_10534_10560.accept 3 ⟨⟨66560000000,71680000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10534 done_p3_10549 (by decide +kernel)
theorem done_p3_10566 : p3_10566.accept 3 ⟨⟨66560000000,69120000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10586 : p3_10586.accept 3 ⟨⟨69120000000,71680000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10566_10597 : f3_10566_10597.accept 3 ⟨⟨66560000000,71680000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10566 done_p3_10586 (by decide +kernel)
theorem done_f3_10534_10597 : f3_10534_10597.accept 3 ⟨⟨66560000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10534_10560 done_f3_10566_10597 (by decide +kernel)
theorem done_f3_10448_10597 : f3_10448_10597.accept 3 ⟨⟨61440000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10448_10528 done_f3_10534_10597 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
