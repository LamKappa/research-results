import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_11161 : p3_11161.accept 3 ⟨⟨40960000000,43520000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11174 : p3_11174.accept 3 ⟨⟨43520000000,46080000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11161_11186 : f3_11161_11186.accept 3 ⟨⟨40960000000,46080000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11161 done_p3_11174 (by decide +kernel)
theorem done_p3_11190 : p3_11190.accept 3 ⟨⟨40960000000,46080000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11161_11205 : f3_11161_11205.accept 3 ⟨⟨40960000000,46080000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11161_11186 done_p3_11190 (by decide +kernel)
theorem done_p3_11211 : p3_11211.accept 3 ⟨⟨46080000000,51200000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11236 : p3_11236.accept 3 ⟨⟨46080000000,48640000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11251 : p3_11251.accept 3 ⟨⟨48640000000,51200000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11236_11262 : f3_11236_11262.accept 3 ⟨⟨46080000000,51200000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11236 done_p3_11251 (by decide +kernel)
theorem done_f3_11211_11262 : f3_11211_11262.accept 3 ⟨⟨46080000000,51200000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11211 done_f3_11236_11262 (by decide +kernel)
theorem done_f3_11161_11262 : f3_11161_11262.accept 3 ⟨⟨40960000000,51200000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11161_11205 done_f3_11211_11262 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
