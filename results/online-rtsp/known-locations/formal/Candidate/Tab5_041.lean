import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_5092 : p5_5092.accept 5 ⟨⟨20480000000,23040000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5107 : p5_5107.accept 5 ⟨⟨20480000000,23040000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5092_5118 : f5_5092_5118.accept 5 ⟨⟨20480000000,23040000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5092 done_p5_5107 (by decide +kernel)
theorem done_p5_5123 : p5_5123.accept 5 ⟨⟨23040000000,25600000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5138 : p5_5138.accept 5 ⟨⟨23040000000,25600000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5123_5149 : f5_5123_5149.accept 5 ⟨⟨23040000000,25600000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5123 done_p5_5138 (by decide +kernel)
theorem done_f5_5092_5149 : f5_5092_5149.accept 5 ⟨⟨20480000000,25600000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5092_5118 done_f5_5123_5149 (by decide +kernel)
theorem done_p5_5155 : p5_5155.accept 5 ⟨⟨20480000000,23040000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5170 : p5_5170.accept 5 ⟨⟨20480000000,23040000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5155_5181 : f5_5155_5181.accept 5 ⟨⟨20480000000,23040000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5155 done_p5_5170 (by decide +kernel)
theorem done_p5_5186 : p5_5186.accept 5 ⟨⟨23040000000,25600000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5201 : p5_5201.accept 5 ⟨⟨23040000000,25600000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5186_5212 : f5_5186_5212.accept 5 ⟨⟨23040000000,25600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5186 done_p5_5201 (by decide +kernel)
theorem done_f5_5155_5212 : f5_5155_5212.accept 5 ⟨⟨20480000000,25600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5155_5181 done_f5_5186_5212 (by decide +kernel)
theorem done_f5_5092_5212 : f5_5092_5212.accept 5 ⟨⟨20480000000,25600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_5092_5149 done_f5_5155_5212 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
