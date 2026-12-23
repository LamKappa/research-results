import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_5445 : p5_5445.accept 5 ⟨⟨30720000000,33280000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5460 : p5_5460.accept 5 ⟨⟨30720000000,33280000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5445_5471 : f5_5445_5471.accept 5 ⟨⟨30720000000,33280000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5445 done_p5_5460 (by decide +kernel)
theorem done_p5_5476 : p5_5476.accept 5 ⟨⟨33280000000,35840000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5489 : p5_5489.accept 5 ⟨⟨33280000000,35840000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5476_5500 : f5_5476_5500.accept 5 ⟨⟨33280000000,35840000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5476 done_p5_5489 (by decide +kernel)
theorem done_f5_5445_5500 : f5_5445_5500.accept 5 ⟨⟨30720000000,35840000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5445_5471 done_f5_5476_5500 (by decide +kernel)
theorem done_p5_5506 : p5_5506.accept 5 ⟨⟨30720000000,33280000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5521 : p5_5521.accept 5 ⟨⟨30720000000,33280000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5506_5532 : f5_5506_5532.accept 5 ⟨⟨30720000000,33280000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5506 done_p5_5521 (by decide +kernel)
theorem done_p5_5537 : p5_5537.accept 5 ⟨⟨33280000000,35840000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5552 : p5_5552.accept 5 ⟨⟨33280000000,35840000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5537_5563 : f5_5537_5563.accept 5 ⟨⟨33280000000,35840000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5537 done_p5_5552 (by decide +kernel)
theorem done_f5_5506_5563 : f5_5506_5563.accept 5 ⟨⟨30720000000,35840000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5506_5532 done_f5_5537_5563 (by decide +kernel)
theorem done_f5_5445_5563 : f5_5445_5563.accept 5 ⟨⟨30720000000,35840000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_5445_5500 done_f5_5506_5563 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
