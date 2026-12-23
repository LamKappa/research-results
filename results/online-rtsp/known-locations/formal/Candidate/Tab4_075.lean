import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_9803 : p4_9803.accept 4 ⟨⟨40960000000,46080000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9820 : p4_9820.accept 4 ⟨⟨40960000000,46080000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9803_9831 : f4_9803_9831.accept 4 ⟨⟨40960000000,46080000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9803 done_p4_9820 (by decide +kernel)
theorem done_p4_9836 : p4_9836.accept 4 ⟨⟨46080000000,51200000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9861 : p4_9861.accept 4 ⟨⟨46080000000,51200000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9836_9878 : f4_9836_9878.accept 4 ⟨⟨46080000000,51200000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9836 done_p4_9861 (by decide +kernel)
theorem done_f4_9803_9878 : f4_9803_9878.accept 4 ⟨⟨40960000000,51200000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9803_9831 done_f4_9836_9878 (by decide +kernel)
theorem done_p4_9882 : p4_9882.accept 4 ⟨⟨40960000000,46080000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9909 : p4_9909.accept 4 ⟨⟨40960000000,46080000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9882_9932 : f4_9882_9932.accept 4 ⟨⟨40960000000,46080000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9882 done_p4_9909 (by decide +kernel)
theorem done_p4_9937 : p4_9937.accept 4 ⟨⟨46080000000,51200000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9952 : p4_9952.accept 4 ⟨⟨46080000000,51200000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9937_9963 : f4_9937_9963.accept 4 ⟨⟨46080000000,51200000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9937 done_p4_9952 (by decide +kernel)
theorem done_f4_9882_9963 : f4_9882_9963.accept 4 ⟨⟨40960000000,51200000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9882_9932 done_f4_9937_9963 (by decide +kernel)
theorem done_f4_9803_9963 : f4_9803_9963.accept 4 ⟨⟨40960000000,51200000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_9803_9878 done_f4_9882_9963 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
