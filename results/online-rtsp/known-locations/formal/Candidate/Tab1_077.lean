import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9387 : p1_9387.accept 1 ⟨⟨61440000000,66560000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9402 : p1_9402.accept 1 ⟨⟨61440000000,66560000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9387_9411 : f1_9387_9411.accept 1 ⟨⟨61440000000,66560000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9387 done_p1_9402 (by decide +kernel)
theorem done_p1_9416 : p1_9416.accept 1 ⟨⟨66560000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9387_9438 : f1_9387_9438.accept 1 ⟨⟨61440000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9387_9411 done_p1_9416 (by decide +kernel)
theorem done_p1_9444 : p1_9444.accept 1 ⟨⟨61440000000,66560000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9466 : p1_9466.accept 1 ⟨⟨66560000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9444_9481 : f1_9444_9481.accept 1 ⟨⟨61440000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9444 done_p1_9466 (by decide +kernel)
theorem done_f1_9387_9481 : f1_9387_9481.accept 1 ⟨⟨61440000000,71680000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9387_9438 done_f1_9444_9481 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
