import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_2041 : p5_2041.accept 5 ⟨⟨10240000000,12800000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2056 : p5_2056.accept 5 ⟨⟨12800000000,15360000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2071 : p5_2071.accept 5 ⟨⟨12800000000,15360000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2056_2082 : f5_2056_2082.accept 5 ⟨⟨12800000000,15360000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2056 done_p5_2071 (by decide +kernel)
theorem done_f5_2041_2082 : f5_2041_2082.accept 5 ⟨⟨10240000000,15360000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_2041 done_f5_2056_2082 (by decide +kernel)
theorem done_p5_2086 : p5_2086.accept 5 ⟨⟨10240000000,12800000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2095 : p5_2095.accept 5 ⟨⟨12800000000,15360000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2110 : p5_2110.accept 5 ⟨⟨12800000000,15360000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2095_2121 : f5_2095_2121.accept 5 ⟨⟨12800000000,15360000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2095 done_p5_2110 (by decide +kernel)
theorem done_f5_2086_2121 : f5_2086_2121.accept 5 ⟨⟨10240000000,15360000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_2086 done_f5_2095_2121 (by decide +kernel)
theorem done_f5_2041_2121 : f5_2041_2121.accept 5 ⟨⟨10240000000,15360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2041_2082 done_f5_2086_2121 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
