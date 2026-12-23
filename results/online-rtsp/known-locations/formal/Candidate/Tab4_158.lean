import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_20730 : p4_20730.accept 4 ⟨⟨102400000000,104960000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20740 : p4_20740.accept 4 ⟨⟨104960000000,107520000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20730_20756 : f4_20730_20756.accept 4 ⟨⟨102400000000,107520000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20730 done_p4_20740 (by decide +kernel)
theorem done_p4_20760 : p4_20760.accept 4 ⟨⟨102400000000,107520000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20730_20771 : f4_20730_20771.accept 4 ⟨⟨102400000000,107520000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20730_20756 done_p4_20760 (by decide +kernel)
theorem done_p4_20777 : p4_20777.accept 4 ⟨⟨107520000000,110080000000⟩,⟨235520000000,238080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20790 : p4_20790.accept 4 ⟨⟨107520000000,110080000000⟩,⟨238080000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20777_20802 : f4_20777_20802.accept 4 ⟨⟨107520000000,110080000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20777 done_p4_20790 (by decide +kernel)
theorem done_p4_20805 : p4_20805.accept 4 ⟨⟨110080000000,112640000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20777_20815 : f4_20777_20815.accept 4 ⟨⟨107520000000,112640000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20777_20802 done_p4_20805 (by decide +kernel)
theorem done_p4_20821 : p4_20821.accept 4 ⟨⟨107520000000,110080000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20838 : p4_20838.accept 4 ⟨⟨110080000000,112640000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20821_20854 : f4_20821_20854.accept 4 ⟨⟨107520000000,112640000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20821 done_p4_20838 (by decide +kernel)
theorem done_f4_20777_20854 : f4_20777_20854.accept 4 ⟨⟨107520000000,112640000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20777_20815 done_f4_20821_20854 (by decide +kernel)
theorem done_f4_20730_20854 : f4_20730_20854.accept 4 ⟨⟨102400000000,112640000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20730_20771 done_f4_20777_20854 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
