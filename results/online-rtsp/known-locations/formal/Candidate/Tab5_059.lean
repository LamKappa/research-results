import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7322 : p5_7322.accept 5 ⟨⟨35840000000,38400000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7337 : p5_7337.accept 5 ⟨⟨35840000000,38400000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7322_7348 : f5_7322_7348.accept 5 ⟨⟨35840000000,38400000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7322 done_p5_7337 (by decide +kernel)
theorem done_p5_7353 : p5_7353.accept 5 ⟨⟨38400000000,40960000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7368 : p5_7368.accept 5 ⟨⟨38400000000,40960000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7353_7379 : f5_7353_7379.accept 5 ⟨⟨38400000000,40960000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7353 done_p5_7368 (by decide +kernel)
theorem done_f5_7322_7379 : f5_7322_7379.accept 5 ⟨⟨35840000000,40960000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7322_7348 done_f5_7353_7379 (by decide +kernel)
theorem done_p5_7385 : p5_7385.accept 5 ⟨⟨35840000000,38400000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7400 : p5_7400.accept 5 ⟨⟨35840000000,38400000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7385_7411 : f5_7385_7411.accept 5 ⟨⟨35840000000,38400000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7385 done_p5_7400 (by decide +kernel)
theorem done_p5_7416 : p5_7416.accept 5 ⟨⟨38400000000,40960000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7431 : p5_7431.accept 5 ⟨⟨38400000000,40960000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7416_7442 : f5_7416_7442.accept 5 ⟨⟨38400000000,40960000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7416 done_p5_7431 (by decide +kernel)
theorem done_f5_7385_7442 : f5_7385_7442.accept 5 ⟨⟨35840000000,40960000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7385_7411 done_f5_7416_7442 (by decide +kernel)
theorem done_f5_7322_7442 : f5_7322_7442.accept 5 ⟨⟨35840000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7322_7379 done_f5_7385_7442 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
