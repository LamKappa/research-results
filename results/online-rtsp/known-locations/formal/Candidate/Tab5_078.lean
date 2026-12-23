import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_9836 : p5_9836.accept 5 ⟨⟨30720000000,35840000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9851 : p5_9851.accept 5 ⟨⟨30720000000,35840000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9836_9862 : f5_9836_9862.accept 5 ⟨⟨30720000000,35840000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9836 done_p5_9851 (by decide +kernel)
theorem done_p5_9867 : p5_9867.accept 5 ⟨⟨35840000000,40960000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9882 : p5_9882.accept 5 ⟨⟨35840000000,40960000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9867_9893 : f5_9867_9893.accept 5 ⟨⟨35840000000,40960000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9867 done_p5_9882 (by decide +kernel)
theorem done_f5_9836_9893 : f5_9836_9893.accept 5 ⟨⟨30720000000,40960000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9836_9862 done_f5_9867_9893 (by decide +kernel)
theorem done_p5_9899 : p5_9899.accept 5 ⟨⟨30720000000,35840000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9914 : p5_9914.accept 5 ⟨⟨30720000000,35840000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9899_9925 : f5_9899_9925.accept 5 ⟨⟨30720000000,35840000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9899 done_p5_9914 (by decide +kernel)
theorem done_p5_9930 : p5_9930.accept 5 ⟨⟨35840000000,40960000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9945 : p5_9945.accept 5 ⟨⟨35840000000,40960000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9930_9956 : f5_9930_9956.accept 5 ⟨⟨35840000000,40960000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9930 done_p5_9945 (by decide +kernel)
theorem done_f5_9899_9956 : f5_9899_9956.accept 5 ⟨⟨30720000000,40960000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9899_9925 done_f5_9930_9956 (by decide +kernel)
theorem done_f5_9836_9956 : f5_9836_9956.accept 5 ⟨⟨30720000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_9836_9893 done_f5_9899_9956 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
