import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_16023 : p3_16023.accept 3 ⟨⟨122880000000,128000000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16041 : p3_16041.accept 3 ⟨⟨128000000000,133120000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16023_16049 : f3_16023_16049.accept 3 ⟨⟨122880000000,133120000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16023 done_p3_16041 (by decide +kernel)
theorem done_p3_16053 : p3_16053.accept 3 ⟨⟨122880000000,133120000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16023_16062 : f3_16023_16062.accept 3 ⟨⟨122880000000,133120000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16023_16049 done_p3_16053 (by decide +kernel)
theorem done_p3_16068 : p3_16068.accept 3 ⟨⟨133120000000,143360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16088 : p3_16088.accept 3 ⟨⟨133120000000,143360000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16068_16097 : f3_16068_16097.accept 3 ⟨⟨133120000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16068 done_p3_16088 (by decide +kernel)
theorem done_f3_16023_16097 : f3_16023_16097.accept 3 ⟨⟨122880000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16023_16062 done_f3_16068_16097 (by decide +kernel)
theorem done_p3_16102 : p3_16102.accept 3 ⟨⟨122880000000,133120000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16126 : p3_16126.accept 3 ⟨⟨133120000000,143360000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16141 : p3_16141.accept 3 ⟨⟨133120000000,143360000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16126_16154 : f3_16126_16154.accept 3 ⟨⟨133120000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16126 done_p3_16141 (by decide +kernel)
theorem done_f3_16102_16154 : f3_16102_16154.accept 3 ⟨⟨122880000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16102 done_f3_16126_16154 (by decide +kernel)
theorem done_f3_16023_16154 : f3_16023_16154.accept 3 ⟨⟨122880000000,143360000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16023_16097 done_f3_16102_16154 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
