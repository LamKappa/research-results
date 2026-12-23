import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_15526 : p5_15526.accept 5 ⟨⟨61440000000,66560000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15541 : p5_15541.accept 5 ⟨⟨61440000000,66560000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15526_15552 : f5_15526_15552.accept 5 ⟨⟨61440000000,66560000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15526 done_p5_15541 (by decide +kernel)
theorem done_p5_15557 : p5_15557.accept 5 ⟨⟨66560000000,71680000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15572 : p5_15572.accept 5 ⟨⟨66560000000,71680000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15557_15583 : f5_15557_15583.accept 5 ⟨⟨66560000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15557 done_p5_15572 (by decide +kernel)
theorem done_f5_15526_15583 : f5_15526_15583.accept 5 ⟨⟨61440000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15526_15552 done_f5_15557_15583 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
