import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4946 : p0_4946.accept 0 ⟨⟨40960000000,46080000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4969 : p0_4969.accept 0 ⟨⟨46080000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4946_4974 : f0_4946_4974.accept 0 ⟨⟨40960000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4946 done_p0_4969 (by decide +kernel)
theorem done_p0_4980 : p0_4980.accept 0 ⟨⟨40960000000,43520000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4997 : p0_4997.accept 0 ⟨⟨43520000000,46080000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4980_5007 : f0_4980_5007.accept 0 ⟨⟨40960000000,46080000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4980 done_p0_4997 (by decide +kernel)
theorem done_p0_5013 : p0_5013.accept 0 ⟨⟨40960000000,43520000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5030 : p0_5030.accept 0 ⟨⟨40960000000,43520000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5013_5041 : f0_5013_5041.accept 0 ⟨⟨40960000000,43520000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5013 done_p0_5030 (by decide +kernel)
theorem done_p0_5045 : p0_5045.accept 0 ⟨⟨43520000000,46080000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5061 : p0_5061.accept 0 ⟨⟨43520000000,46080000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5045_5072 : f0_5045_5072.accept 0 ⟨⟨43520000000,46080000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5045 done_p0_5061 (by decide +kernel)
theorem done_f0_5013_5072 : f0_5013_5072.accept 0 ⟨⟨40960000000,46080000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5013_5041 done_f0_5045_5072 (by decide +kernel)
theorem done_f0_4980_5072 : f0_4980_5072.accept 0 ⟨⟨40960000000,46080000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4980_5007 done_f0_5013_5072 (by decide +kernel)
theorem done_p0_5076 : p0_5076.accept 0 ⟨⟨46080000000,51200000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5089 : p0_5089.accept 0 ⟨⟨46080000000,48640000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5110 : p0_5110.accept 0 ⟨⟨48640000000,51200000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5089_5125 : f0_5089_5125.accept 0 ⟨⟨46080000000,51200000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5089 done_p0_5110 (by decide +kernel)
theorem done_f0_5076_5125 : f0_5076_5125.accept 0 ⟨⟨46080000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5076 done_f0_5089_5125 (by decide +kernel)
theorem done_f0_4980_5125 : f0_4980_5125.accept 0 ⟨⟨40960000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4980_5072 done_f0_5076_5125 (by decide +kernel)
theorem done_f0_4946_5125 : f0_4946_5125.accept 0 ⟨⟨40960000000,51200000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4946_4974 done_f0_4980_5125 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
