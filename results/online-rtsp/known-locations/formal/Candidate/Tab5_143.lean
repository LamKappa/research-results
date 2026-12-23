import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_18299 : p5_18299.accept 5 ⟨⟨61440000000,66560000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18314 : p5_18314.accept 5 ⟨⟨61440000000,66560000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18299_18325 : f5_18299_18325.accept 5 ⟨⟨61440000000,66560000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18299 done_p5_18314 (by decide +kernel)
theorem done_p5_18330 : p5_18330.accept 5 ⟨⟨66560000000,71680000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18345 : p5_18345.accept 5 ⟨⟨66560000000,71680000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18330_18356 : f5_18330_18356.accept 5 ⟨⟨66560000000,71680000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18330 done_p5_18345 (by decide +kernel)
theorem done_f5_18299_18356 : f5_18299_18356.accept 5 ⟨⟨61440000000,71680000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18299_18325 done_f5_18330_18356 (by decide +kernel)
theorem done_p5_18362 : p5_18362.accept 5 ⟨⟨61440000000,66560000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18377 : p5_18377.accept 5 ⟨⟨61440000000,66560000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18362_18388 : f5_18362_18388.accept 5 ⟨⟨61440000000,66560000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18362 done_p5_18377 (by decide +kernel)
theorem done_p5_18393 : p5_18393.accept 5 ⟨⟨66560000000,71680000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18408 : p5_18408.accept 5 ⟨⟨66560000000,71680000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18393_18419 : f5_18393_18419.accept 5 ⟨⟨66560000000,71680000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18393 done_p5_18408 (by decide +kernel)
theorem done_f5_18362_18419 : f5_18362_18419.accept 5 ⟨⟨61440000000,71680000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18362_18388 done_f5_18393_18419 (by decide +kernel)
theorem done_f5_18299_18419 : f5_18299_18419.accept 5 ⟨⟨61440000000,71680000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_18299_18356 done_f5_18362_18419 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
