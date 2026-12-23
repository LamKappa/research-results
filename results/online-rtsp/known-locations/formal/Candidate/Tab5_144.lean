import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_18426 : p5_18426.accept 5 ⟨⟨71680000000,76800000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18441 : p5_18441.accept 5 ⟨⟨71680000000,76800000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18426_18452 : f5_18426_18452.accept 5 ⟨⟨71680000000,76800000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18426 done_p5_18441 (by decide +kernel)
theorem done_p5_18457 : p5_18457.accept 5 ⟨⟨76800000000,81920000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18472 : p5_18472.accept 5 ⟨⟨76800000000,81920000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18457_18483 : f5_18457_18483.accept 5 ⟨⟨76800000000,81920000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18457 done_p5_18472 (by decide +kernel)
theorem done_f5_18426_18483 : f5_18426_18483.accept 5 ⟨⟨71680000000,81920000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18426_18452 done_f5_18457_18483 (by decide +kernel)
theorem done_p5_18489 : p5_18489.accept 5 ⟨⟨71680000000,76800000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18504 : p5_18504.accept 5 ⟨⟨71680000000,76800000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18489_18515 : f5_18489_18515.accept 5 ⟨⟨71680000000,76800000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18489 done_p5_18504 (by decide +kernel)
theorem done_p5_18520 : p5_18520.accept 5 ⟨⟨76800000000,81920000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18535 : p5_18535.accept 5 ⟨⟨76800000000,81920000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18520_18546 : f5_18520_18546.accept 5 ⟨⟨76800000000,81920000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18520 done_p5_18535 (by decide +kernel)
theorem done_f5_18489_18546 : f5_18489_18546.accept 5 ⟨⟨71680000000,81920000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18489_18515 done_f5_18520_18546 (by decide +kernel)
theorem done_f5_18426_18546 : f5_18426_18546.accept 5 ⟨⟨71680000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_18426_18483 done_f5_18489_18546 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
