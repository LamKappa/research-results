import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_23517 : p5_23517.accept 5 ⟨⟨92160000000,97280000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23532 : p5_23532.accept 5 ⟨⟨92160000000,97280000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23517_23543 : f5_23517_23543.accept 5 ⟨⟨92160000000,97280000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23517 done_p5_23532 (by decide +kernel)
theorem done_p5_23548 : p5_23548.accept 5 ⟨⟨97280000000,102400000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23563 : p5_23563.accept 5 ⟨⟨97280000000,102400000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23548_23574 : f5_23548_23574.accept 5 ⟨⟨97280000000,102400000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23548 done_p5_23563 (by decide +kernel)
theorem done_f5_23517_23574 : f5_23517_23574.accept 5 ⟨⟨92160000000,102400000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23517_23543 done_f5_23548_23574 (by decide +kernel)
theorem done_p5_23580 : p5_23580.accept 5 ⟨⟨92160000000,97280000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23595 : p5_23595.accept 5 ⟨⟨92160000000,97280000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23580_23606 : f5_23580_23606.accept 5 ⟨⟨92160000000,97280000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23580 done_p5_23595 (by decide +kernel)
theorem done_p5_23611 : p5_23611.accept 5 ⟨⟨97280000000,102400000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23626 : p5_23626.accept 5 ⟨⟨97280000000,102400000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23611_23637 : f5_23611_23637.accept 5 ⟨⟨97280000000,102400000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23611 done_p5_23626 (by decide +kernel)
theorem done_f5_23580_23637 : f5_23580_23637.accept 5 ⟨⟨92160000000,102400000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23580_23606 done_f5_23611_23637 (by decide +kernel)
theorem done_f5_23517_23637 : f5_23517_23637.accept 5 ⟨⟨92160000000,102400000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_23517_23574 done_f5_23580_23637 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
