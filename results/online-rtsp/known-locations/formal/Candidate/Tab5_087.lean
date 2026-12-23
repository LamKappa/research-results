import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_10957 : p5_10957.accept 5 ⟨⟨40960000000,43520000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10981 : p5_10981.accept 5 ⟨⟨43520000000,46080000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10957_10992 : f5_10957_10992.accept 5 ⟨⟨40960000000,46080000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_10957 done_p5_10981 (by decide +kernel)
theorem done_p5_10998 : p5_10998.accept 5 ⟨⟨40960000000,43520000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11013 : p5_11013.accept 5 ⟨⟨40960000000,43520000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10998_11024 : f5_10998_11024.accept 5 ⟨⟨40960000000,43520000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10998 done_p5_11013 (by decide +kernel)
theorem done_p5_11029 : p5_11029.accept 5 ⟨⟨43520000000,46080000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11042 : p5_11042.accept 5 ⟨⟨43520000000,46080000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11029_11053 : f5_11029_11053.accept 5 ⟨⟨43520000000,46080000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11029 done_p5_11042 (by decide +kernel)
theorem done_f5_10998_11053 : f5_10998_11053.accept 5 ⟨⟨40960000000,46080000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10998_11024 done_f5_11029_11053 (by decide +kernel)
theorem done_f5_10957_11053 : f5_10957_11053.accept 5 ⟨⟨40960000000,46080000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_10957_10992 done_f5_10998_11053 (by decide +kernel)
theorem done_p5_11059 : p5_11059.accept 5 ⟨⟨46080000000,51200000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11086 : p5_11086.accept 5 ⟨⟨46080000000,48640000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11105 : p5_11105.accept 5 ⟨⟨48640000000,51200000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11086_11116 : f5_11086_11116.accept 5 ⟨⟨46080000000,51200000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_11086 done_p5_11105 (by decide +kernel)
theorem done_f5_11059_11116 : f5_11059_11116.accept 5 ⟨⟨46080000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11059 done_f5_11086_11116 (by decide +kernel)
theorem done_f5_10957_11116 : f5_10957_11116.accept 5 ⟨⟨40960000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10957_11053 done_f5_11059_11116 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
