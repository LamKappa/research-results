import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_21057 : p4_21057.accept 4 ⟨⟨122880000000,128000000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21077 : p4_21077.accept 4 ⟨⟨128000000000,133120000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21057_21093 : f4_21057_21093.accept 4 ⟨⟨122880000000,133120000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_21057 done_p4_21077 (by decide +kernel)
theorem done_p4_21099 : p4_21099.accept 4 ⟨⟨122880000000,128000000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21112 : p4_21112.accept 4 ⟨⟨122880000000,128000000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21099_21123 : f4_21099_21123.accept 4 ⟨⟨122880000000,128000000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21099 done_p4_21112 (by decide +kernel)
theorem done_p4_21128 : p4_21128.accept 4 ⟨⟨128000000000,133120000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21143 : p4_21143.accept 4 ⟨⟨128000000000,133120000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21128_21156 : f4_21128_21156.accept 4 ⟨⟨128000000000,133120000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21128 done_p4_21143 (by decide +kernel)
theorem done_f4_21099_21156 : f4_21099_21156.accept 4 ⟨⟨122880000000,133120000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21099_21123 done_f4_21128_21156 (by decide +kernel)
theorem done_f4_21057_21156 : f4_21057_21156.accept 4 ⟨⟨122880000000,133120000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_21057_21093 done_f4_21099_21156 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
