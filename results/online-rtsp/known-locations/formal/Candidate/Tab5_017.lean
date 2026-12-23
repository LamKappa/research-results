import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_2128 : p5_2128.accept 5 ⟨⟨15360000000,17920000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2143 : p5_2143.accept 5 ⟨⟨15360000000,17920000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2128_2154 : f5_2128_2154.accept 5 ⟨⟨15360000000,17920000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2128 done_p5_2143 (by decide +kernel)
theorem done_p5_2159 : p5_2159.accept 5 ⟨⟨17920000000,20480000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2174 : p5_2174.accept 5 ⟨⟨17920000000,20480000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2159_2185 : f5_2159_2185.accept 5 ⟨⟨17920000000,20480000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2159 done_p5_2174 (by decide +kernel)
theorem done_f5_2128_2185 : f5_2128_2185.accept 5 ⟨⟨15360000000,20480000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2128_2154 done_f5_2159_2185 (by decide +kernel)
theorem done_p5_2191 : p5_2191.accept 5 ⟨⟨15360000000,17920000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2206 : p5_2206.accept 5 ⟨⟨15360000000,17920000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2191_2217 : f5_2191_2217.accept 5 ⟨⟨15360000000,17920000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2191 done_p5_2206 (by decide +kernel)
theorem done_p5_2222 : p5_2222.accept 5 ⟨⟨17920000000,20480000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2237 : p5_2237.accept 5 ⟨⟨17920000000,20480000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2222_2248 : f5_2222_2248.accept 5 ⟨⟨17920000000,20480000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2222 done_p5_2237 (by decide +kernel)
theorem done_f5_2191_2248 : f5_2191_2248.accept 5 ⟨⟨15360000000,20480000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2191_2217 done_f5_2222_2248 (by decide +kernel)
theorem done_f5_2128_2248 : f5_2128_2248.accept 5 ⟨⟨15360000000,20480000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2128_2185 done_f5_2191_2248 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
