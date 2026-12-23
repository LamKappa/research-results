import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5251 : p0_5251.accept 0 ⟨⟨40960000000,43520000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5266 : p0_5266.accept 0 ⟨⟨40960000000,43520000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5251_5283 : f0_5251_5283.accept 0 ⟨⟨40960000000,43520000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5251 done_p0_5266 (by decide +kernel)
theorem done_p0_5288 : p0_5288.accept 0 ⟨⟨43520000000,46080000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5303 : p0_5303.accept 0 ⟨⟨43520000000,46080000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5288_5322 : f0_5288_5322.accept 0 ⟨⟨43520000000,46080000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5288 done_p0_5303 (by decide +kernel)
theorem done_f0_5251_5322 : f0_5251_5322.accept 0 ⟨⟨40960000000,46080000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5251_5283 done_f0_5288_5322 (by decide +kernel)
theorem done_p0_5328 : p0_5328.accept 0 ⟨⟨40960000000,43520000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5347 : p0_5347.accept 0 ⟨⟨40960000000,43520000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5328_5362 : f0_5328_5362.accept 0 ⟨⟨40960000000,43520000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5328 done_p0_5347 (by decide +kernel)
theorem done_p0_5367 : p0_5367.accept 0 ⟨⟨43520000000,46080000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5394 : p0_5394.accept 0 ⟨⟨43520000000,46080000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5367_5415 : f0_5367_5415.accept 0 ⟨⟨43520000000,46080000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5367 done_p0_5394 (by decide +kernel)
theorem done_f0_5328_5415 : f0_5328_5415.accept 0 ⟨⟨40960000000,46080000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5328_5362 done_f0_5367_5415 (by decide +kernel)
theorem done_f0_5251_5415 : f0_5251_5415.accept 0 ⟨⟨40960000000,46080000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5251_5322 done_f0_5328_5415 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
