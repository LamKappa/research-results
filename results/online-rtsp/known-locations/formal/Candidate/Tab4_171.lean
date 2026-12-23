import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_22354 : p4_22354.accept 4 ⟨⟨122880000000,128000000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22381 : p4_22381.accept 4 ⟨⟨128000000000,133120000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22396 : p4_22396.accept 4 ⟨⟨128000000000,133120000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22381_22409 : f4_22381_22409.accept 4 ⟨⟨128000000000,133120000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22381 done_p4_22396 (by decide +kernel)
theorem done_f4_22354_22409 : f4_22354_22409.accept 4 ⟨⟨122880000000,133120000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_22354 done_f4_22381_22409 (by decide +kernel)
theorem done_p4_22415 : p4_22415.accept 4 ⟨⟨122880000000,128000000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22430 : p4_22430.accept 4 ⟨⟨122880000000,128000000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22415_22441 : f4_22415_22441.accept 4 ⟨⟨122880000000,128000000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22415 done_p4_22430 (by decide +kernel)
theorem done_p4_22446 : p4_22446.accept 4 ⟨⟨128000000000,133120000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22461 : p4_22461.accept 4 ⟨⟨128000000000,133120000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22446_22472 : f4_22446_22472.accept 4 ⟨⟨128000000000,133120000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22446 done_p4_22461 (by decide +kernel)
theorem done_f4_22415_22472 : f4_22415_22472.accept 4 ⟨⟨122880000000,133120000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22415_22441 done_f4_22446_22472 (by decide +kernel)
theorem done_f4_22354_22472 : f4_22354_22472.accept 4 ⟨⟨122880000000,133120000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22354_22409 done_f4_22415_22472 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
