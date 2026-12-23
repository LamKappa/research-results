import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_10326 : p4_10326.accept 4 ⟨⟨61440000000,66560000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10350 : p4_10350.accept 4 ⟨⟨61440000000,64000000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10370 : p4_10370.accept 4 ⟨⟨64000000000,66560000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10350_10376 : f4_10350_10376.accept 4 ⟨⟨61440000000,66560000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10350 done_p4_10370 (by decide +kernel)
theorem done_f4_10326_10376 : f4_10326_10376.accept 4 ⟨⟨61440000000,66560000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10326 done_f4_10350_10376 (by decide +kernel)
theorem done_p4_10381 : p4_10381.accept 4 ⟨⟨66560000000,71680000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10326_10403 : f4_10326_10403.accept 4 ⟨⟨61440000000,71680000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10326_10376 done_p4_10381 (by decide +kernel)
theorem done_p4_10409 : p4_10409.accept 4 ⟨⟨61440000000,66560000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10436 : p4_10436.accept 4 ⟨⟨61440000000,64000000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10445 : p4_10445.accept 4 ⟨⟨64000000000,66560000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10436_10463 : f4_10436_10463.accept 4 ⟨⟨61440000000,66560000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10436 done_p4_10445 (by decide +kernel)
theorem done_f4_10409_10463 : f4_10409_10463.accept 4 ⟨⟨61440000000,66560000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10409 done_f4_10436_10463 (by decide +kernel)
theorem done_p4_10468 : p4_10468.accept 4 ⟨⟨66560000000,71680000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10481 : p4_10481.accept 4 ⟨⟨66560000000,71680000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10468_10492 : f4_10468_10492.accept 4 ⟨⟨66560000000,71680000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10468 done_p4_10481 (by decide +kernel)
theorem done_f4_10409_10492 : f4_10409_10492.accept 4 ⟨⟨61440000000,71680000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10409_10463 done_f4_10468_10492 (by decide +kernel)
theorem done_f4_10326_10492 : f4_10326_10492.accept 4 ⟨⟨61440000000,71680000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_10326_10403 done_f4_10409_10492 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
