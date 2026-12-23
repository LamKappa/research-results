import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_11138 : p1_11138.accept 1 ⟨⟨122880000000,128000000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11153 : p1_11153.accept 1 ⟨⟨128000000000,130560000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11156 : p1_11156.accept 1 ⟨⟨130560000000,133120000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11166 : p1_11166.accept 1 ⟨⟨130560000000,131840000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11183 : p1_11183.accept 1 ⟨⟨131840000000,133120000000⟩,⟨12800000000,14080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11212 : p1_11212.accept 1 ⟨⟨131840000000,133120000000⟩,⟨14080000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11183_11226 : f1_11183_11226.accept 1 ⟨⟨131840000000,133120000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11183 done_p1_11212 (by decide +kernel)
theorem done_f1_11166_11226 : f1_11166_11226.accept 1 ⟨⟨130560000000,133120000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11166 done_f1_11183_11226 (by decide +kernel)
theorem done_f1_11156_11226 : f1_11156_11226.accept 1 ⟨⟨130560000000,133120000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11156 done_f1_11166_11226 (by decide +kernel)
theorem done_f1_11153_11226 : f1_11153_11226.accept 1 ⟨⟨128000000000,133120000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11153 done_f1_11156_11226 (by decide +kernel)
theorem done_p1_11230 : p1_11230.accept 1 ⟨⟨128000000000,130560000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11258 : p1_11258.accept 1 ⟨⟨130560000000,131840000000⟩,⟨15360000000,16640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11282 : p1_11282.accept 1 ⟨⟨130560000000,131840000000⟩,⟨16640000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11258_11283 : f1_11258_11283.accept 1 ⟨⟨130560000000,131840000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11258 done_p1_11282 (by decide +kernel)
theorem done_p1_11286 : p1_11286.accept 1 ⟨⟨131840000000,133120000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11258_11290 : f1_11258_11290.accept 1 ⟨⟨130560000000,133120000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11258_11283 done_p1_11286 (by decide +kernel)
theorem done_p1_11294 : p1_11294.accept 1 ⟨⟨130560000000,133120000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11258_11305 : f1_11258_11305.accept 1 ⟨⟨130560000000,133120000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11258_11290 done_p1_11294 (by decide +kernel)
theorem done_f1_11230_11305 : f1_11230_11305.accept 1 ⟨⟨128000000000,133120000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11230 done_f1_11258_11305 (by decide +kernel)
theorem done_f1_11153_11305 : f1_11153_11305.accept 1 ⟨⟨128000000000,133120000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11153_11226 done_f1_11230_11305 (by decide +kernel)
theorem done_f1_11138_11305 : f1_11138_11305.accept 1 ⟨⟨122880000000,133120000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11138 done_f1_11153_11305 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
