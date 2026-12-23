import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_5186 : p4_5186.accept 4 ⟨⟨40960000000,46080000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5205 : p4_5205.accept 4 ⟨⟨40960000000,46080000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5186_5218 : f4_5186_5218.accept 4 ⟨⟨40960000000,46080000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5186 done_p4_5205 (by decide +kernel)
theorem done_p4_5225 : p4_5225.accept 4 ⟨⟨46080000000,51200000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5244 : p4_5244.accept 4 ⟨⟨46080000000,51200000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5225_5259 : f4_5225_5259.accept 4 ⟨⟨46080000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5225 done_p4_5244 (by decide +kernel)
theorem done_f4_5186_5259 : f4_5186_5259.accept 4 ⟨⟨40960000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5186_5218 done_f4_5225_5259 (by decide +kernel)
theorem done_p4_5265 : p4_5265.accept 4 ⟨⟨40960000000,46080000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5282 : p4_5282.accept 4 ⟨⟨40960000000,46080000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5265_5295 : f4_5265_5295.accept 4 ⟨⟨40960000000,46080000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5265 done_p4_5282 (by decide +kernel)
theorem done_p4_5300 : p4_5300.accept 4 ⟨⟨46080000000,51200000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5322 : p4_5322.accept 4 ⟨⟨46080000000,51200000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5300_5340 : f4_5300_5340.accept 4 ⟨⟨46080000000,51200000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5300 done_p4_5322 (by decide +kernel)
theorem done_f4_5265_5340 : f4_5265_5340.accept 4 ⟨⟨40960000000,51200000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5265_5295 done_f4_5300_5340 (by decide +kernel)
theorem done_f4_5186_5340 : f4_5186_5340.accept 4 ⟨⟨40960000000,51200000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_5186_5259 done_f4_5265_5340 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
