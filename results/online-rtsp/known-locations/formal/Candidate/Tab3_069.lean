import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_8828 : p3_8828.accept 3 ⟨⟨40960000000,43520000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8853 : p3_8853.accept 3 ⟨⟨43520000000,46080000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8828_8871 : f3_8828_8871.accept 3 ⟨⟨40960000000,46080000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8828 done_p3_8853 (by decide +kernel)
theorem done_p3_8875 : p3_8875.accept 3 ⟨⟨40960000000,43520000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8888 : p3_8888.accept 3 ⟨⟨43520000000,46080000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8875_8908 : f3_8875_8908.accept 3 ⟨⟨40960000000,46080000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8875 done_p3_8888 (by decide +kernel)
theorem done_f3_8828_8908 : f3_8828_8908.accept 3 ⟨⟨40960000000,46080000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8828_8871 done_f3_8875_8908 (by decide +kernel)
theorem done_p3_8915 : p3_8915.accept 3 ⟨⟨46080000000,48640000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8931 : p3_8931.accept 3 ⟨⟨48640000000,51200000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8945 : p3_8945.accept 3 ⟨⟨48640000000,51200000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8931_8956 : f3_8931_8956.accept 3 ⟨⟨48640000000,51200000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8931 done_p3_8945 (by decide +kernel)
theorem done_f3_8915_8956 : f3_8915_8956.accept 3 ⟨⟨46080000000,51200000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8915 done_f3_8931_8956 (by decide +kernel)
theorem done_p3_8961 : p3_8961.accept 3 ⟨⟨46080000000,48640000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8985 : p3_8985.accept 3 ⟨⟨48640000000,51200000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9000 : p3_9000.accept 3 ⟨⟨48640000000,51200000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8985_9011 : f3_8985_9011.accept 3 ⟨⟨48640000000,51200000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8985 done_p3_9000 (by decide +kernel)
theorem done_f3_8961_9011 : f3_8961_9011.accept 3 ⟨⟨46080000000,51200000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8961 done_f3_8985_9011 (by decide +kernel)
theorem done_f3_8915_9011 : f3_8915_9011.accept 3 ⟨⟨46080000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8915_8956 done_f3_8961_9011 (by decide +kernel)
theorem done_f3_8828_9011 : f3_8828_9011.accept 3 ⟨⟨40960000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8828_8908 done_f3_8915_9011 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
